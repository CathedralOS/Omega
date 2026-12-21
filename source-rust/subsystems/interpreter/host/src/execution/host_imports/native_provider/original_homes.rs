// We manage one physical shared-memory allocation per authenticated interpreter
// root in the native provider sponsor process, backing resident scalars and
// worker-linked pointer slots so parent mapping addresses never cross IPC.

use super::super::scalar_codec::{decode, encode, scalar_extent};
use native_provider_runtime::{
    NativeHomeId, NativePointerSlot, NativePointerTarget, NativeProviderError,
    NativeProviderProcess,
};
use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, ScalarType, StructuralTypeId};
use std::{
    cell::RefCell,
    rc::Rc,
    sync::{Arc, Mutex},
    time::Duration,
};
use terminal_interpreter::{
    TerminalEffectRejection, TerminalOriginalScalarBackings, TerminalOriginalScalarValue,
    TerminalOriginalStorageLoan, TerminalOriginalStorageRequest, TerminalOriginalStorageRoot,
    TerminalScalarBacking, TerminalScalarValue,
};

pub(in super::super) fn rejection(reason: impl Into<String>) -> TerminalEffectRejection {
    TerminalEffectRejection::new(reason)
}

pub(super) struct Sponsor {
    command: Option<native_provider_runtime::NativeProviderCommand>, // Consumed on lazy first worker start.
    process: Option<NativeProviderProcess>,
    failure: Option<String>, // Latched terminal error; blocks further IPC and prevents relaunching a stale incarnation.
    references: Rc<super::provider_results::LeaseRegistry>, // Non-zero active count blocks retirement in `finish`.
}

impl Sponsor {
    pub fn with<T>(
        &mut self,
        f: impl FnOnce(&mut NativeProviderProcess) -> Result<T, NativeProviderError>,
    ) -> Result<T, TerminalEffectRejection> {
        if let Some(reason) = &self.failure {
            return Err(rejection(reason.clone()));
        }
        if self.process.is_none() {
            // Release earlier incarnations that have since been reaped.
            native_provider_runtime::settle_native_provider_quarantine();
            let command = self
                .command
                .take()
                .ok_or_else(|| rejection("no explicit native provider sponsor"))?;
            match command.start(Duration::from_secs(30)) {
                Ok(process) => self.process = Some(process),
                Err(error) => {
                    self.failure = Some(error.to_string());
                    return Err(rejection(error.to_string()));
                }
            }
        }
        self.drain_released().map_err(|error| {
            self.failure = Some(error.to_string());
            rejection(error.to_string())
        })?;
        f(self.process.as_mut().unwrap()).map_err(|error| {
            self.failure = Some(error.to_string());
            rejection(error.to_string())
        })
    }

    fn existing(&mut self) -> Result<&mut NativeProviderProcess, NativeProviderError> {
        if let Some(reason) = &self.failure {
            return Err(NativeProviderError {
                reason: reason.clone(),
                status: None,
            });
        }
        self.process.as_mut().ok_or_else(|| NativeProviderError {
            reason: "native provider incarnation is not live".into(),
            status: None,
        })
    }

    fn drain_released(&mut self) -> Result<(), NativeProviderError> {
        for reference in self.references.take_released() {
            self.existing()?.release_provider_reference(reference)?;
        }
        Ok(())
    }

    fn completed<T>(
        &mut self,
        result: Result<T, NativeProviderError>,
    ) -> Result<T, NativeProviderError> {
        if self.failure.is_none()
            && let Err(error) = &result
        {
            self.failure = Some(error.to_string());
        }
        result
    }

    pub fn call(
        &mut self,
        adapter: native_provider_runtime::NativeAdapterId,
        arguments: &[native_provider_runtime::NativeArgument<'_>],
    ) -> Result<Vec<u8>, NativeProviderError> {
        let result = self
            .drain_released()
            .and_then(|()| self.existing()?.call(adapter, arguments));
        self.completed(result)
    }

    fn call_provider_reference(
        &mut self,
        adapter: native_provider_runtime::NativeAdapterId,
        arguments: &[native_provider_runtime::NativeArgument<'_>],
    ) -> Result<native_provider_runtime::NativeProviderReference, NativeProviderError> {
        let result = self
            .drain_released()
            .and_then(|()| self.existing()?.call_provider_reference(adapter, arguments));
        self.completed(result)
    }

    pub(super) fn read_provider_reference(
        &mut self,
        reference: native_provider_runtime::NativeProviderReference,
        offset: usize,
        output: &mut [u8],
    ) -> Result<(), TerminalEffectRejection> {
        // A backing read may only use its installed incarnation. It must not
        // launch a replacement worker when an old reference becomes stale.
        let result = self.drain_released().and_then(|()| {
            self.existing()?
                .read_provider_reference(reference, offset, output)
        });
        self.completed(result)
            .map_err(|error| rejection(error.to_string()))
    }

    pub fn finish(&mut self) -> Result<(), TerminalEffectRejection> {
        // This check also precedes failure teardown: an error cannot erase a
        // still-observable reference's lease accounting.
        if self.references.active() != 0 {
            return Err(rejection(
                "native provider incarnation still has live result references",
            ));
        }
        if self.failure.is_some() {
            self.references.take_released();
            self.process.take();
            return Ok(());
        }
        let result = self
            .drain_released()
            .map_err(|error| rejection(error.to_string()))
            .and_then(|()| match self.process.take() {
                Some(process) => process
                    .close()
                    .map_err(|error| rejection(error.to_string())),
                None => Ok(()),
            });
        self.failure = Some("native provider incarnation has retired".into());
        result
    }
}

#[derive(Clone)]
pub(in super::super) struct NativeContext {
    pub(super) sponsor: Rc<RefCell<Sponsor>>,
    homes: Rc<RefCell<OriginalHomeTable>>,
    available: bool,
    services: crate::execution::TerminalNativeServiceDelegation,
    // Shared with the emulated allocator so host and emulated addresses stay disjoint.
    addresses: Arc<Mutex<super::super::allocation::AllocationValues>>,
}

// Linear scan avoids allocating and hashing a slot array for small tables;
// once entries exceed 16, we switch to open addressing at <=50% load.
const INLINE_LOOKUP_LIMIT: usize = 16;

fn mix_u64(mut value: u64) -> u64 {
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

fn hash_root_key(key: (u64, u64)) -> u64 {
    mix_u64(key.0.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ key.1)
}

fn hash_coordinate_segments(segments: &[Path]) -> u64 {
    let mut state = mix_u64(segments.len() as u64 ^ 0x243f_6a88_85a3_08d3);
    for segment in segments {
        let encoded = match *segment {
            Path::Field(field_id) => (1u64 << 62) ^ field_id.get(),
            Path::FixedIndex(element_index) => (2u64 << 62) ^ element_index,
            Path::Case(case_id) => (3u64 << 62) ^ case_id.get(),
            Path::Referent => 0x517c_c1b7_2722_0a95,
        };
        state = mix_u64(state.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ encoded);
    }
    state
}

fn hash_established_key(namespace: u64, allocation: u64, segments: &[Path]) -> u64 {
    mix_u64(
        hash_root_key((namespace, allocation)).wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ hash_coordinate_segments(segments),
    )
}

const EMPTY_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct OriginalHomeTable {
    entries: Vec<((u64, u64), OriginalHome)>,
    slots: Option<Box<[u32]>>,
}

impl OriginalHomeTable {
    fn find_index(&self, key: (u64, u64)) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(entry_key, _)| *entry_key == key);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (hash_root_key(key) as usize) & slot_mask;
        loop {
            let raw_index = slots[slot_position];
            if raw_index == EMPTY_SLOT {
                return None;
            }
            let entry_index = raw_index as usize;
            if self.entries[entry_index].0 == key {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn find(&self, key: (u64, u64)) -> Option<&OriginalHome> {
        let home_index = self.find_index(key)?;
        Some(&self.entries[home_index].1)
    }

    fn entry_mut(&mut self, home_index: usize) -> &mut OriginalHome {
        &mut self.entries[home_index].1
    }

    fn insert(&mut self, key: (u64, u64), home: OriginalHome) -> &mut OriginalHome {
        let entry_index = self.entries.len();
        self.entries.push((key, home));
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > INLINE_LOOKUP_LIMIT {
            self.rehash();
        }
        &mut self.entries[entry_index].1
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (entry_key, _)) in self.entries.iter().enumerate() {
            let slot_value = u32::try_from(entry_index).expect("original home table exceeds u32");
            let mut slot_position = (hash_root_key(*entry_key) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = slot_value;
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let key_hash = hash_root_key(self.entries[entry_index].0);
        let slot_value = u32::try_from(entry_index).expect("original home table exceeds u32");
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = slot_value;
    }

    fn iter(&self) -> impl Iterator<Item = &OriginalHome> {
        self.entries.iter().map(|(_, home)| home)
    }

    fn iter_mut(&mut self) -> impl Iterator<Item = &mut OriginalHome> {
        self.entries.iter_mut().map(|(_, home)| home)
    }
}

struct CoordinateEntryTable<V> {
    entries: Vec<(u64, Vec<Path>, V)>,
    slots: Option<Box<[u32]>>,
}

impl<V> Default for CoordinateEntryTable<V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }
}

impl<V> CoordinateEntryTable<V> {
    fn find_index_with_hash(&self, key_hash: u64, segments: &[Path]) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.iter().position(|(entry_hash, existing, _)| {
                *entry_hash == key_hash && existing.as_slice() == segments
            });
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        loop {
            let raw_index = slots[slot_position];
            if raw_index == EMPTY_SLOT {
                return None;
            }
            let entry_index = raw_index as usize;
            let (entry_hash, existing, _) = &self.entries[entry_index];
            if *entry_hash == key_hash && existing.as_slice() == segments {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn get(&self, segments: &[Path]) -> Option<&V> {
        let key_hash = hash_coordinate_segments(segments);
        let entry_index = self.find_index_with_hash(key_hash, segments)?;
        Some(&self.entries[entry_index].2)
    }

    fn insert(&mut self, segments: Vec<Path>, value: V) {
        let key_hash = hash_coordinate_segments(&segments);
        if let Some(entry_index) = self.find_index_with_hash(key_hash, &segments) {
            self.entries[entry_index].2 = value;
            return;
        }
        self.push_new(key_hash, segments, value);
    }

    fn push_new(&mut self, key_hash: u64, segments: Vec<Path>, value: V) {
        let entry_index = self.entries.len();
        self.entries.push((key_hash, segments, value));
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > INLINE_LOOKUP_LIMIT {
            self.rehash();
        }
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (entry_hash, _, _)) in self.entries.iter().enumerate() {
            let slot_value =
                u32::try_from(entry_index).expect("coordinate entry table exceeds u32");
            let mut slot_position = (*entry_hash as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = slot_value;
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let key_hash = self.entries[entry_index].0;
        let slot_value = u32::try_from(entry_index).expect("coordinate entry table exceeds u32");
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = slot_value;
    }

    fn values(&self) -> impl Iterator<Item = &V> {
        self.entries.iter().map(|(_, _, value)| value)
    }

    fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.entries.iter_mut().map(|(_, _, value)| value)
    }
}

#[derive(Default)]
struct EstablishedScalarSet<'req> {
    entries: Vec<(u64, u64, u64, &'req [Path])>,
    slots: Option<Box<[u32]>>,
}

impl<'req> EstablishedScalarSet<'req> {
    fn contains_with_hash(
        &self,
        key_hash: u64,
        namespace: u64,
        allocation: u64,
        segments: &[Path],
    ) -> bool {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.iter().any(|&(entry_hash, ns, alloc, path)| {
                entry_hash == key_hash && ns == namespace && alloc == allocation && path == segments
            });
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            let entry_index = slots[slot_position] as usize;
            let (entry_hash, ns, alloc, path) = self.entries[entry_index];
            if entry_hash == key_hash && ns == namespace && alloc == allocation && path == segments
            {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
        false
    }

    fn contains(&self, namespace: u64, allocation: u64, segments: &[Path]) -> bool {
        let key_hash = hash_established_key(namespace, allocation, segments);
        self.contains_with_hash(key_hash, namespace, allocation, segments)
    }

    fn insert(&mut self, namespace: u64, allocation: u64, segments: &'req [Path]) {
        let key_hash = hash_established_key(namespace, allocation, segments);
        if self.contains_with_hash(key_hash, namespace, allocation, segments) {
            return;
        }
        let entry_index = self.entries.len();
        self.entries
            .push((key_hash, namespace, allocation, segments));
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > INLINE_LOOKUP_LIMIT {
            self.rehash();
        }
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &(entry_hash, _, _, _)) in self.entries.iter().enumerate() {
            let slot_value =
                u32::try_from(entry_index).expect("established scalar set exceeds u32");
            let mut slot_position = (entry_hash as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = slot_value;
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let key_hash = self.entries[entry_index].0;
        let slot_value = u32::try_from(entry_index).expect("established scalar set exceeds u32");
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = slot_value;
    }
}

struct OriginalHome {
    root: TerminalOriginalStorageRoot,
    structural_type: Option<StructuralTypeId>, // None for raw byte allocations; Some for typed roots.
    home: NativeHomeId,
    extent: usize,
    alignment: usize,
    cells: CoordinateEntryTable<Rc<Resident>>, // Resident scalar backings keyed by canonical path.
    references: CoordinateEntryTable<(usize, Option<NativePointerTarget>)>, // Pointer slot offsets and last-linked worker targets for post-call validation.
}

impl OriginalHome {
    fn cell(&self, path: &[Path]) -> Option<&Rc<Resident>> {
        self.cells.get(path)
    }

    fn insert_cell(&mut self, path: Vec<Path>, resident: Rc<Resident>) {
        self.cells.insert(path, resident);
    }

    fn reference(&self, path: &[Path]) -> Option<(usize, Option<NativePointerTarget>)> {
        self.references.get(path).copied()
    }

    fn ensure_reference(
        &mut self,
        path: &[Path],
        offset: usize,
    ) -> Result<(), TerminalEffectRejection> {
        let key_hash = hash_coordinate_segments(path);
        match self.references.find_index_with_hash(key_hash, path) {
            Some(entry_index) => {
                if self.references.entries[entry_index].2.0 != offset {
                    return Err(rejection(
                        "native reference slot changed original coordinates",
                    ));
                }
            }
            None => {
                self.references
                    .push_new(key_hash, path.to_vec(), (offset, None));
            }
        }
        Ok(())
    }
}

struct Resident {
    sponsor: Rc<RefCell<Sponsor>>,
    home: NativeHomeId,
    offset: usize,
    stored: ScalarType,
    logical: ScalarType,
}

impl std::fmt::Debug for Resident {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("NativeOriginalScalar")
            .field("home", &self.home)
            .field("offset", &self.offset)
            .finish_non_exhaustive()
    }
}

impl TerminalScalarBacking for Resident {
    fn read(&self) -> Result<TerminalScalarValue, TerminalEffectRejection> {
        let size = scalar_extent(self.stored)?;
        let mut bytes = [0; 16];
        self.sponsor
            .borrow_mut()
            .with(|process| process.read_home(self.home, self.offset, &mut bytes[..size]))?;
        decode(&bytes[..size], self.stored, self.logical)
    }

    fn write(&self, value: TerminalScalarValue) -> Result<(), TerminalEffectRejection> {
        if value.scalar_type() != self.logical {
            return Err(rejection("native resident logical carrier changed"));
        }
        let bytes = encode(value, self.stored)?;
        let size = scalar_extent(self.stored)?;
        self.sponsor
            .borrow_mut()
            .with(|process| process.write_home(self.home, self.offset, &bytes[..size]))
    }
}

impl NativeContext {
    pub fn new(
        command: Option<native_provider_runtime::NativeProviderCommand>,
        services: crate::execution::TerminalNativeServiceDelegation,
        addresses: Arc<Mutex<super::super::allocation::AllocationValues>>,
    ) -> Self {
        Self {
            available: command.is_some(),
            services,
            addresses,
            sponsor: Rc::new(RefCell::new(Sponsor {
                command,
                process: None,
                failure: None,
                references: Rc::new(super::provider_results::LeaseRegistry::default()),
            })),
            homes: Rc::new(RefCell::new(OriginalHomeTable::default())),
        }
    }

    pub fn available(&self) -> bool {
        self.available
    }

    pub fn services(&self) -> crate::execution::TerminalNativeServiceDelegation {
        self.services
    }

    pub fn finish(&self) -> Result<(), TerminalEffectRejection> {
        self.sponsor.borrow_mut().finish()
    }

    pub(super) fn call_provider_reference(
        &self,
        adapter: native_provider_runtime::NativeAdapterId,
        arguments: &[native_provider_runtime::NativeArgument<'_>],
    ) -> Result<Rc<super::provider_results::Lease>, NativeProviderError> {
        let mut sponsor = self.sponsor.borrow_mut();
        let result = sponsor
            .call_provider_reference(adapter, arguments)
            .and_then(|reference| {
                sponsor
                    .references
                    .retain(reference, Rc::clone(&self.sponsor))
            });
        sponsor.completed(result)
    }

    // A native import may receive only an address the host itself returned.
    pub(super) fn host_address_argument(
        &self,
        value: TerminalScalarValue,
    ) -> Result<Vec<u8>, TerminalEffectRejection> {
        let address = host_address_value(value)?;
        let addresses = self.addresses.lock().map_err(|_| poisoned_addresses())?;
        if !addresses.is_host_address(address) {
            return Err(rejection(
                "native import argument is not an address the host returned",
            ));
        }
        Ok(address.to_le_bytes().to_vec())
    }

    pub(super) fn host_address_result(
        &self,
        bytes: &[u8],
        scalar: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalEffectRejection> {
        let ScalarType::Integer(scalar_type) = scalar else {
            return Err(rejection("host address result lost its address carrier"));
        };
        let address = u64::from_le_bytes(
            bytes
                .try_into()
                .map_err(|_| rejection("host address result has the wrong width"))?,
        );
        self.addresses
            .lock()
            .map_err(|_| poisoned_addresses())?
            .admit_host_address(address)?;
        // Null names no storage and carries no provenance; every other value
        // keeps its host provenance so the interpreter refuses to mix it with
        // its own addresses.
        Ok(if address == 0 {
            TerminalScalarValue::Integer {
                scalar_type,
                value: semantic_vocabulary::IntegerValue::Unsigned(0),
            }
        } else {
            TerminalScalarValue::HostAddress {
                scalar_type,
                address,
            }
        })
    }

    pub(super) fn prepare(
        &self,
        requests: &[TerminalOriginalStorageRequest],
        codecs: &super::values::ReferenceCodecs,
    ) -> Result<TerminalOriginalScalarBackings, TerminalEffectRejection> {
        let mut result = Vec::with_capacity(requests.len());
        let mut homes = self.homes.borrow_mut();
        let mut established_here = EstablishedScalarSet::default();
        for request in requests {
            let layout = if request.byte_extent().is_some() {
                None
            } else {
                Some(exact_layout(&codecs.layouts, request.structural_type())?)
            };
            let (extent, alignment) = match (request.byte_extent(), layout) {
                (Some(extent), None) if request.references().is_empty() => (extent, 1),
                (None, Some(layout)) => (layout.byte_size as usize, usize::from(layout.alignment)),
                _ => {
                    return Err(rejection(
                        "original byte backing contains unsupported reference slots",
                    ));
                }
            };
            let structural_type = layout.map(|_| request.structural_type());
            let root = request.root();
            let key = (root.namespace(), root.allocation());
            let original = match homes.find_index(key) {
                Some(home_index) => homes.entry_mut(home_index),
                None => {
                    let home = self
                        .sponsor
                        .borrow_mut()
                        .with(|process| process.create_home(extent.max(1), alignment))?;
                    homes.insert(
                        key,
                        OriginalHome {
                            root,
                            structural_type,
                            home,
                            extent,
                            alignment,
                            cells: CoordinateEntryTable::default(),
                            references: CoordinateEntryTable::default(),
                        },
                    )
                }
            };
            if original.root != root
                || original.structural_type != structural_type
                || original.extent != extent
                || original.alignment != alignment
            {
                return Err(rejection(
                    "original native root changed artifact, type or geometry",
                ));
            }
            for value in request.allocation_contents() {
                self.prepare_scalar(
                    original,
                    layout,
                    extent,
                    &mut established_here,
                    value,
                    false,
                )?;
            }
            let mut row = Vec::with_capacity(request.values().len());
            for value in request.values() {
                let backing = self.prepare_scalar(
                    original,
                    layout,
                    extent,
                    &mut established_here,
                    value,
                    true,
                )?;
                row.push(backing.ok_or_else(|| {
                    rejection("original scalar lost its returned resident backing")
                })?);
            }
            for reference in request.references() {
                let offset = reference_location(
                    layout.ok_or_else(|| {
                        rejection("byte owner cannot materialize reference slots")
                    })?,
                    reference.path(),
                )?;
                original.ensure_reference(reference.path(), offset)?;
            }
            result.push(row);
        }
        drop(homes);
        for request in requests {
            for reference in request.references() {
                let codec = codecs.get(&reference.referent_type()).ok_or_else(|| {
                    rejection("native reference target has no exact produced codec")
                })?;
                let (home, offset) = self.loan(reference.target(), codec)?;
                let target = NativePointerTarget {
                    home,
                    offset,
                    byte_size: codec.extent,
                    alignment: codec.alignment,
                };
                let slot = self.reference_slot(
                    &request.loan(),
                    &reference.path()[request.referent().len()..],
                )?;
                self.sponsor
                    .borrow_mut()
                    .with(|process| process.link_pointer(slot, target))?;
                self.record_reference(slot, target)?;
            }
        }
        Ok(result)
    }

    fn prepare_scalar<'req>(
        &self,
        original: &mut OriginalHome,
        layout: Option<&NativeBorrowedStorageLayout>,
        extent: usize,
        established_here: &mut EstablishedScalarSet<'req>,
        value: &'req TerminalOriginalScalarValue,
        resident: bool,
    ) -> Result<Option<Rc<dyn TerminalScalarBacking>>, TerminalEffectRejection> {
        let (offset, logical, stored) = match layout {
            Some(layout) => scalar_location(layout, value.path())?,
            None => {
                let [Path::FixedIndex(index)] = value.path() else {
                    return Err(rejection("original byte owner lost its exact byte index"));
                };
                let offset = usize::try_from(*index)
                    .map_err(|_| rejection("original byte index exceeds the host address space"))?;
                let logical = value.value().scalar_type();
                if offset >= extent
                    || !matches!(logical, ScalarType::Integer(integer) if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && integer.bits() == Some(8))
                {
                    return Err(rejection(
                        "original byte owner has an invalid byte coordinate or carrier",
                    ));
                }
                (offset, logical, logical)
            }
        };
        if value.value().scalar_type() != logical {
            return Err(rejection("original scalar differs from native recipe"));
        }
        if let Some(existing) = original.cell(value.path()) {
            let backing: Rc<dyn TerminalScalarBacking> = existing.clone();
            if existing.offset != offset
                || existing.logical != logical
                || existing.stored != stored
                || match value.backing() {
                    Some(actual) => !Rc::ptr_eq(actual, &backing),
                    None => !established_here.contains(
                        original.root.namespace(),
                        original.root.allocation(),
                        value.path(),
                    ),
                }
                || backing.read()? != value.value()
            {
                return Err(rejection(
                    "original scalar no longer names the same resident home",
                ));
            }
            return Ok(Some(backing));
        }
        if value.backing().is_some() {
            return Err(rejection(
                "resident scalar belongs to a different original allocation",
            ));
        }
        if !resident {
            let bytes = encode(value.value(), stored)?;
            let size = scalar_extent(stored)?;
            self.sponsor
                .borrow_mut()
                .with(|process| process.write_home(original.home, offset, &bytes[..size]))?;
            return Ok(None);
        }
        let resident_cell = Rc::new(Resident {
            sponsor: self.sponsor.clone(),
            home: original.home,
            offset,
            logical,
            stored,
        });
        resident_cell.write(value.value())?;
        original.insert_cell(value.path().to_vec(), resident_cell.clone());
        established_here.insert(
            original.root.namespace(),
            original.root.allocation(),
            value.path(),
        );
        Ok(Some(resident_cell as Rc<dyn TerminalScalarBacking>))
    }

    pub(super) fn reference_slot(
        &self,
        loan: &TerminalOriginalStorageLoan,
        relative: &[Path],
    ) -> Result<NativePointerSlot, TerminalEffectRejection> {
        let root = loan.root();
        let homes = self.homes.borrow();
        let original = homes
            .find((root.namespace(), root.allocation()))
            .filter(|home| home.root == root)
            .ok_or_else(|| rejection("native reference slot lost its original root"))?;
        let offset = if relative.is_empty() {
            original
                .reference(loan.referent())
                .ok_or_else(|| rejection("native reference slot was not captured"))?
                .0
        } else {
            let referent = loan.referent();
            let mut path = Vec::with_capacity(referent.len() + relative.len());
            path.extend_from_slice(referent);
            path.extend_from_slice(relative);
            original
                .reference(&path)
                .ok_or_else(|| rejection("native reference slot was not captured"))?
                .0
        };
        Ok(NativePointerSlot {
            home: original.home,
            offset,
        })
    }

    pub(super) fn record_reference(
        &self,
        slot: NativePointerSlot,
        target: NativePointerTarget,
    ) -> Result<(), TerminalEffectRejection> {
        let mut homes = self.homes.borrow_mut();
        let home = homes
            .iter_mut()
            .find(|home| home.home == slot.home)
            .ok_or_else(|| rejection("native reference lost its original home"))?;
        let mut found = false;
        for (offset, current) in home.references.values_mut() {
            if *offset == slot.offset {
                *current = Some(target);
                found = true;
            }
        }
        if !found {
            return Err(rejection("native reference has no captured slot"));
        }
        Ok(())
    }

    pub(super) fn validate_references(&self) -> Result<(), TerminalEffectRejection> {
        for home in self.homes.borrow().iter() {
            for (offset, target) in home.references.values() {
                let target =
                    target.ok_or_else(|| rejection("native reference link was not initialized"))?;
                if !self.sponsor.borrow_mut().with(|process| {
                    process.pointer_matches(
                        NativePointerSlot {
                            home: home.home,
                            offset: *offset,
                        },
                        target,
                    )
                })? {
                    return Err(rejection(
                        "native provider changed a reference outside its captured completion selection",
                    ));
                }
            }
        }
        Ok(())
    }

    pub(super) fn loan(
        &self,
        loan: &TerminalOriginalStorageLoan,
        view: &super::values::StorageCodec,
    ) -> Result<(NativeHomeId, usize), TerminalEffectRejection> {
        let root = loan.root();
        let homes = self.homes.borrow();
        let original = homes
            .find((root.namespace(), root.allocation()))
            .filter(|home| home.root == root)
            .ok_or_else(|| rejection("original native allocation is absent"))?;
        let mut base = None;
        for field in &view.fields {
            let path = loan.scalar_path(&field.path).ok_or_else(|| {
                rejection("native view scalar has no authenticated original path")
            })?;
            let cell = original
                .cell(&path)
                .ok_or_else(|| rejection("native view includes an unestablished scalar"))?;
            if cell.logical != field.logical || cell.stored != field.stored {
                return Err(rejection("native view changes the original scalar codec"));
            }
            let offset = cell
                .offset
                .checked_sub(field.offset)
                .ok_or_else(|| rejection("native view precedes its original allocation"))?;
            if base.is_some_and(|base| base != offset) {
                return Err(rejection(
                    "native view fields disagree on their original range",
                ));
            }
            base = Some(offset);
        }
        if !view.references.is_empty() {
            let referent = loan.referent();
            let mut reference_path_scratch = Vec::with_capacity(referent.len() + 2);
            for field in &view.references {
                reference_path_scratch.clear();
                reference_path_scratch.extend_from_slice(referent);
                reference_path_scratch.extend_from_slice(&field.path);
                let (actual, _) = original.reference(&reference_path_scratch).ok_or_else(|| {
                    rejection("native view includes an unestablished reference slot")
                })?;
                let offset = actual.checked_sub(field.offset).ok_or_else(|| {
                    rejection("native reference view precedes its original allocation")
                })?;
                if base.is_some_and(|base| base != offset) {
                    return Err(rejection(
                        "native reference and scalar fields disagree on their original range",
                    ));
                }
                base = Some(offset);
            }
        }
        let base =
            base.ok_or_else(|| rejection("native view has no represented initialized contents"))?;
        if base % view.alignment != 0
            || original.alignment < view.alignment
            || base
                .checked_add(view.extent)
                .is_none_or(|end| end > original.extent)
        {
            return Err(rejection(
                "native view exceeds the original allocation geometry",
            ));
        }
        Ok((original.home, base))
    }

    pub(super) fn byte_loan(
        &self,
        loan: &TerminalOriginalStorageLoan,
    ) -> Result<(NativeHomeId, usize, usize), TerminalEffectRejection> {
        let (captured_offset, length) = loan
            .byte_window()
            .ok_or_else(|| rejection("native byte view lost its sealed original window"))?;
        let root = loan.root();
        let homes = self.homes.borrow();
        let original = homes
            .find((root.namespace(), root.allocation()))
            .filter(|home| home.root == root)
            .ok_or_else(|| rejection("native byte view has no original allocation"))?;
        let mut base = None;
        for index in 0..length {
            let path = loan
                .scalar_path(&[Path::FixedIndex(index as u64)])
                .ok_or_else(|| rejection("native byte view includes an uncaptured byte"))?;
            let cell = original
                .cell(&path)
                .ok_or_else(|| rejection("native byte view includes an unestablished byte"))?;
            if !matches!(cell.logical, ScalarType::Integer(integer) if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && integer.bits() == Some(8))
                || cell.stored != cell.logical
            {
                return Err(rejection(
                    "native byte view changes its original byte representation",
                ));
            }
            let start = cell
                .offset
                .checked_sub(index)
                .ok_or_else(|| rejection("native byte view precedes its original home"))?;
            if base.is_some_and(|base| base != start) {
                return Err(rejection(
                    "native byte view is not one contiguous original window",
                ));
            }
            base = Some(start);
        }
        let base = match base {
            Some(base) => base,
            None if original.structural_type.is_none() => captured_offset,
            None => {
                return Err(rejection(
                    "empty typed byte view requires its retained target anchor",
                ));
            }
        };
        if base
            .checked_add(length)
            .is_none_or(|end| end > original.extent)
        {
            return Err(rejection(
                "native byte view exceeds its original allocation",
            ));
        }
        Ok((original.home, base, length))
    }
}

pub(super) fn exact_layout(
    layouts: &[NativeBorrowedStorageLayout],
    structural_type: StructuralTypeId,
) -> Result<&NativeBorrowedStorageLayout, TerminalEffectRejection> {
    let mut matches = layouts
        .iter()
        .filter(|layout| layout.structural_type == structural_type);
    let layout = matches
        .next()
        .ok_or_else(|| rejection("native original allocation has no retained layout recipe"))?;
    if matches.next().is_some() {
        return Err(rejection("native original allocation layout is ambiguous"));
    }
    Ok(layout)
}

fn scalar_location(
    layout: &NativeBorrowedStorageLayout,
    actual: &[Path],
) -> Result<(usize, ScalarType, ScalarType), TerminalEffectRejection> {
    let mut selected = None;
    for field in layout.fields() {
        let path = layout.field_path(field);
        if path.len() != actual.len() {
            continue;
        }
        let repetitions = layout.field_repetitions(field);
        let mut offset = field.byte_offset as usize;
        let mut matched = true;
        for (position, (expected, actual_segment)) in path.zip(actual).enumerate() {
            if let Some(dimension) = repetitions
                .iter()
                .find(|dimension| dimension.path_position == position)
            {
                let Path::FixedIndex(index) = actual_segment else {
                    matched = false;
                    break;
                };
                if expected != Path::FixedIndex(0) || *index >= dimension.length {
                    matched = false;
                    break;
                }
                offset = offset
                    .checked_add(
                        usize::try_from(
                            index
                                .checked_mul(u64::from(dimension.byte_stride))
                                .ok_or_else(|| rejection("native array displacement overflow"))?,
                        )
                        .map_err(|_| rejection("native array displacement exceeds host range"))?,
                    )
                    .ok_or_else(|| rejection("native array displacement overflow"))?;
            } else if expected != *actual_segment {
                matched = false;
                break;
            }
        }
        if !matched {
            continue;
        }
        if selected.is_some()
            || offset
                .checked_add(scalar_extent(field.stored_scalar)?)
                .is_none_or(|end| end > layout.byte_size as usize)
        {
            return Err(rejection(
                "native scalar recipe overlaps or exceeds its original allocation",
            ));
        }
        selected = Some((offset, field.logical_scalar, field.stored_scalar));
    }
    selected.ok_or_else(|| rejection("original scalar has no exact native path/codec"))
}

fn reference_location(
    layout: &NativeBorrowedStorageLayout,
    actual: &[Path],
) -> Result<usize, TerminalEffectRejection> {
    let mut selected = None;
    for recipe in layout.opaque_regions() {
        let repetitions = layout.opaque_region_repetitions(recipe);
        if repetitions.is_empty() {
            let path = layout.opaque_region_path(recipe);
            if path.len() == actual.len() && path.eq(actual.iter().copied()) {
                let offset = recipe.byte_offset as usize;
                if selected.is_some()
                    || recipe.byte_size != 8
                    || !offset.is_multiple_of(8)
                    || offset
                        .checked_add(8)
                        .is_none_or(|end| end > layout.byte_size as usize)
                {
                    return Err(rejection(
                        "native reference slot is ambiguous or outside its original allocation",
                    ));
                }
                selected = Some(offset);
            }
            continue;
        }
        let has_duplicate_position = repetitions.iter().enumerate().any(|(dim_index, dim)| {
            repetitions[..dim_index]
                .iter()
                .any(|earlier| earlier.path_position == dim.path_position)
        });
        if has_duplicate_position {
            super::super::borrowed_storage::geometry::expand_coordinates(
                layout.opaque_region_path(recipe).collect(),
                recipe.byte_offset as usize,
                repetitions,
                &mut |path, offset| {
                    if path == actual {
                        if selected.is_some()
                            || recipe.byte_size != 8
                            || offset % 8 != 0
                            || offset
                                .checked_add(8)
                                .is_none_or(|end| end > layout.byte_size as usize)
                        {
                            return Err(rejection(
                                "native reference slot is ambiguous or outside its original allocation",
                            ));
                        }
                        selected = Some(offset);
                    }
                    Ok(())
                },
            )?;
            continue;
        }
        // Validate dimensions in declaration order identically to coordinate
        // expansion (including zero-length short-circuit and max-offset bounds)
        // without allocating or enumerating the Cartesian product.
        let mut max_offset = recipe.byte_offset as usize;
        let mut empty_expansion = false;
        for dimension in repetitions {
            if dimension.length == 0 {
                empty_expansion = true;
                break;
            }
            if layout
                .opaque_region_path(recipe)
                .nth(dimension.path_position)
                != Some(Path::FixedIndex(0))
            {
                return Err(rejection(
                    "native reference slot has an invalid repetition template",
                ));
            }
            let max_displacement = (dimension.length - 1)
                .checked_mul(u64::from(dimension.byte_stride))
                .and_then(|value| usize::try_from(value).ok())
                .ok_or_else(|| rejection("native array displacement overflow"))?;
            max_offset = max_offset
                .checked_add(max_displacement)
                .ok_or_else(|| rejection("native array displacement overflow"))?;
        }
        if empty_expansion {
            continue;
        }
        let template_path = layout.opaque_region_path(recipe);
        if template_path.len() != actual.len() {
            continue;
        }
        let mut offset = recipe.byte_offset as usize;
        let mut matched = true;
        for (position, (expected, actual_segment)) in template_path.zip(actual).enumerate() {
            if let Some(dimension) = repetitions
                .iter()
                .find(|dimension| dimension.path_position == position)
            {
                let Path::FixedIndex(element_index) = actual_segment else {
                    matched = false;
                    break;
                };
                if *element_index >= dimension.length {
                    matched = false;
                    break;
                }
                let displacement = element_index
                    .checked_mul(u64::from(dimension.byte_stride))
                    .and_then(|value| usize::try_from(value).ok())
                    .ok_or_else(|| rejection("native array displacement overflow"))?;
                offset = offset
                    .checked_add(displacement)
                    .ok_or_else(|| rejection("native array displacement overflow"))?;
            } else if expected != *actual_segment {
                matched = false;
                break;
            }
        }
        if matched {
            if selected.is_some()
                || recipe.byte_size != 8
                || !offset.is_multiple_of(8)
                || offset
                    .checked_add(8)
                    .is_none_or(|end| end > layout.byte_size as usize)
            {
                return Err(rejection(
                    "native reference slot is ambiguous or outside its original allocation",
                ));
            }
            selected = Some(offset);
        }
    }
    selected
        .ok_or_else(|| rejection("original reference has no exact produced pointer-slot recipe"))
}

fn poisoned_addresses() -> TerminalEffectRejection {
    rejection("host address ledger was poisoned")
}

// Only a host-provenance address or null may reach a native import: an
// interpreter address names interpreter storage the host cannot see.
fn host_address_value(value: TerminalScalarValue) -> Result<u64, TerminalEffectRejection> {
    let carrier = |scalar_type| {
        super::super::scalar_codec::is_host_address_carrier(ScalarType::Integer(scalar_type))
    };
    match value {
        TerminalScalarValue::HostAddress {
            scalar_type,
            address,
        } if carrier(scalar_type) => Ok(address),
        TerminalScalarValue::Integer {
            scalar_type,
            value: semantic_vocabulary::IntegerValue::Unsigned(0),
        } if carrier(scalar_type) => Ok(0),
        TerminalScalarValue::Integer { scalar_type, .. } if carrier(scalar_type) => Err(rejection(
            "native import argument is not an address the host returned",
        )),
        TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::Integer { .. }
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => Err(rejection(
            "native address argument lost its address carrier",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerType, IntegerValue};

    #[test]
    fn only_host_addresses_and_null_return_to_a_native_import() {
        let address = IntegerType::address(64).unwrap();
        let host = TerminalScalarValue::HostAddress {
            scalar_type: address,
            address: 0x7000,
        };
        assert_eq!(host_address_value(host).unwrap(), 0x7000);
        let null = TerminalScalarValue::Integer {
            scalar_type: address,
            value: IntegerValue::Unsigned(0),
        };
        assert_eq!(host_address_value(null).unwrap(), 0);
        // An interpreter address with the same number is not the host's.
        let interpreter = TerminalScalarValue::Integer {
            scalar_type: address,
            value: IntegerValue::Unsigned(0x7000),
        };
        assert!(host_address_value(interpreter).is_err());
    }

    #[test]
    fn reference_location_resolves_large_repeated_arrays_directly() {
        use runtime_abi::NativeStorageRepetition;
        use semantic_vocabulary::StructuralFieldId;

        let outer_field = StructuralFieldId::new(1).unwrap();
        let inner_field = StructuralFieldId::new(2).unwrap();
        let template = vec![
            Path::Field(outer_field),
            Path::FixedIndex(0),
            Path::FixedIndex(0),
            Path::Field(inner_field),
        ];
        let repetitions = vec![
            NativeStorageRepetition {
                path_position: 1,
                length: 100_000,
                byte_stride: 256,
            },
            NativeStorageRepetition {
                path_position: 2,
                length: 16,
                byte_stride: 16,
            },
        ];
        let layout = NativeBorrowedStorageLayout::new(
            StructuralTypeId::new(1).unwrap(),
            30_000_000,
            8,
            [],
            [],
            [(template, repetitions, 8, 8)],
        );
        let actual = [
            Path::Field(outer_field),
            Path::FixedIndex(4096),
            Path::FixedIndex(7),
            Path::Field(inner_field),
        ];
        // 8 + 4096*256 + 7*16 = 1_048_696
        assert_eq!(reference_location(&layout, &actual).unwrap(), 1_048_696);

        // Out-of-bounds element index is rejected.
        let oob = [
            Path::Field(outer_field),
            Path::FixedIndex(4096),
            Path::FixedIndex(16),
            Path::Field(inner_field),
        ];
        assert!(reference_location(&layout, &oob).is_err());

        // Zero-length outer dimension produces no matches even if a later dimension would be invalid.
        let zero_layout = NativeBorrowedStorageLayout::new(
            StructuralTypeId::new(2).unwrap(),
            1024,
            8,
            [],
            [],
            [(
                vec![Path::Field(outer_field), Path::FixedIndex(0)],
                vec![
                    NativeStorageRepetition {
                        path_position: 1,
                        length: 0,
                        byte_stride: 16,
                    },
                    NativeStorageRepetition {
                        path_position: 99,
                        length: 4,
                        byte_stride: 16,
                    },
                ],
                8,
                8,
            )],
        );
        assert!(
            reference_location(
                &zero_layout,
                &[Path::Field(outer_field), Path::FixedIndex(0)]
            )
            .is_err()
        );
    }

    #[test]
    fn coordinate_entry_table_and_established_set_rehash_past_inline_limit() {
        use semantic_vocabulary::StructuralFieldId;

        let mut coordinates = CoordinateEntryTable::default();
        let mut paths = Vec::new();
        for step in (1u64..=36).rev() {
            let field_id = StructuralFieldId::new(step).unwrap();
            let segments = vec![Path::Field(field_id), Path::FixedIndex(step * 3)];
            coordinates.insert(segments.clone(), step * 10);
            coordinates.insert(segments.clone(), step * 10 + 1);
            paths.push((step, segments));
        }
        assert!(coordinates.slots.is_some());
        assert_eq!(coordinates.entries.len(), 36);
        for (step, segments) in &paths {
            assert_eq!(coordinates.get(segments), Some(&(step * 10 + 1)));
        }
        assert_eq!(coordinates.get(&[Path::FixedIndex(9999)]), None);

        let mut established = EstablishedScalarSet::default();
        for (step, segments) in &paths {
            established.insert(*step % 5, *step * 7, segments.as_slice());
            established.insert(*step % 5, *step * 7, segments.as_slice());
        }
        assert!(established.slots.is_some());
        assert_eq!(established.entries.len(), 36);
        for (step, segments) in &paths {
            assert!(established.contains(*step % 5, *step * 7, segments.as_slice()));
        }
        assert!(!established.contains(99, 99, &[Path::FixedIndex(0)]));
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn internal_native_provider_worker() {
        crate::run_native_provider_worker_if_requested();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn provider_result_leases_preserve_live_leaf_custody_and_retirement() {
        use super::super::values::{ScalarField, StorageCodec};
        use platform_custody::temporary_directory::TemporaryDirectory;
        use semantic_vocabulary::{IntegerSign, StructuralFieldId};
        use std::process::Command;
        use terminal_interpreter::{
            TerminalEffectResult, TerminalReferencePayload, TerminalStorageContents,
        };
        let directory = TemporaryDirectory::create("provider-result-leases", false).unwrap();
        let library = directory.path().join("libomega_pair.so");
        let provider = directory.path().join("provider.c");
        let version = directory.path().join("provider.map");
        std::fs::write(&provider,
            "#include <stdint.h>\nstruct Pair { int32_t left; int32_t right; };\nstatic const struct Pair cell = { 37, 91 };\nconst struct Pair *omega_reference_pair(void) { return &cell; }\n").unwrap();
        std::fs::write(
            &version,
            "PAIR_1.0 { global: omega_reference_pair; local: *; };\n",
        )
        .unwrap();
        let output = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()))
            .args([
                "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC",
            ])
            .arg(format!("-Wl,--version-script={}", version.display()))
            .arg(&provider)
            .arg("-o")
            .arg(&library)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let codec = StorageCodec {
            structural_type: StructuralTypeId::new(1).unwrap(),
            extent: 8,
            alignment: 4,
            fields: [0, 4]
                .into_iter()
                .enumerate()
                .map(|(index, offset)| ScalarField {
                    path: vec![Path::Field(
                        StructuralFieldId::new(index as u64 + 1).unwrap(),
                    )],
                    offset,
                    logical: scalar,
                    stored: scalar,
                })
                .collect(),
            references: vec![],
        };
        for failed in [false, true] {
            let mut worker = Command::new(std::env::current_exe().unwrap());
            worker.args(["internal_native_provider_worker", "--nocapture"]);
            let (worker, product) = native_provider_sponsor::test_support::pointer_result_worker(
                worker,
                &library,
                b"omega_reference_pair",
                b"PAIR_1.0",
            );
            let context = NativeContext::new(
                Some(worker),
                crate::execution::TerminalNativeServiceDelegation::MatchingHost,
                Arc::new(Mutex::new(
                    super::super::super::allocation::AllocationValues::default(),
                )),
            );
            let adapter = context
                .sponsor
                .borrow_mut()
                .with(|process| {
                    process.install_published_with_result(
                        &product,
                        &[],
                        native_provider_runtime::NativeResultStorage::SharedProviderReference {
                            byte_size: codec.extent,
                            alignment: codec.alignment,
                        },
                    )
                })
                .unwrap();
            let lease = context.call_provider_reference(adapter, &[]).unwrap();
            let reference = lease.reference;
            // The C provider returns the same object every time. Occurrence
            // identities must never imply disjoint external regions.
            let other = context.call_provider_reference(adapter, &[]).unwrap();
            assert_ne!(reference, other.reference);
            assert_eq!(context.sponsor.borrow().references.active(), 2);
            drop(other);
            let TerminalEffectResult::Reference(value) =
                super::super::provider_results::complete(lease, &codec, &[0, 1]).unwrap()
            else {
                panic!("live provider result")
            };
            let TerminalReferencePayload::Resident {
                aggregate,
                mut scalars,
            } = value.referent
            else {
                panic!("resident payload")
            };
            assert_eq!(context.sponsor.borrow().references.active(), 1);
            assert_eq!(scalars.len(), 2);
            let mut originals = aggregate.fields;
            originals.sort_unstable_by(|left, right| left.path.cmp(&right.path));
            for (scalar, original) in scalars.iter().zip(originals) {
                assert_eq!(scalar.path, original.path);
                let TerminalStorageContents::Scalar { value, .. } = original.contents else {
                    panic!("plain scalar field")
                };
                assert_eq!(scalar.backing.read().unwrap(), value);
                assert!(scalar.backing.write(value).is_err());
            }
            let cloned = scalars[0].clone();
            assert_eq!(scalars[0], cloned);
            drop(scalars.remove(0));
            assert!(
                context
                    .finish()
                    .unwrap_err()
                    .reason
                    .contains("live result references")
            );
            drop(scalars);
            assert_eq!(context.sponsor.borrow().references.active(), 1);
            if failed {
                context.sponsor.borrow_mut().failure = Some("forced test sponsor failure".into());
                assert!(cloned.backing.read().is_err());
                assert!(
                    context
                        .finish()
                        .unwrap_err()
                        .reason
                        .contains("live result references")
                );
            }
            let retained_sponsor = Rc::downgrade(&context.sponsor);
            drop(context);
            // Only the one result lease now pins this worker, across either
            // backing's clones and after the importing context is gone.
            assert_eq!(retained_sponsor.strong_count(), 1);
            if !failed {
                assert!(cloned.backing.read().is_ok());
            }
            let retained_sponsor = retained_sponsor.upgrade().unwrap();
            let mut sponsor = retained_sponsor.borrow_mut();
            // Last drop must only queue its release, even under this borrow.
            drop(cloned);
            assert_eq!(sponsor.references.active(), 0);
            sponsor.finish().unwrap();
            assert!(sponsor.process.is_none());
            assert!(
                sponsor
                    .read_provider_reference(reference, 0, &mut [0; 4])
                    .is_err()
            );
            assert!(sponsor.process.is_none());
        }
    }
}
