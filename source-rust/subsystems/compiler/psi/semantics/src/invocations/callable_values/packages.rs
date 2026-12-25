// Records package-admitted callable contract transitions at checked field
// writes, field reads, and opened indirect calls without supplying candidate
// callees (`callable_values` submodule).

use super::*;
use semantic_vocabulary::StructuralFieldId;
use std::hash::{Hash, Hasher};

const INLINE_SITE_LIMIT: usize = 16;
const EMPTY_SITE_BUCKET: u32 = u32::MAX;

struct SiteSlotHasher(u64);

impl SiteSlotHasher {
    #[inline]
    fn new() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }
}

impl Hasher for SiteSlotHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut state = self.0;
        for &byte in bytes {
            state ^= u64::from(byte);
            state = state.wrapping_mul(0x0000_0100_0000_01b3);
        }
        self.0 = state;
    }
}

#[inline]
fn hash_write_key(position: DescriptorPosition, location: &DescriptorLocation) -> u64 {
    let mut hasher = SiteSlotHasher::new();
    position.hash(&mut hasher);
    location.hash(&mut hasher);
    hasher.finish()
}

#[inline]
fn hash_operation_key(operation: OperationId) -> u64 {
    let mut hasher = SiteSlotHasher::new();
    operation.hash(&mut hasher);
    hasher.finish()
}

struct PackageCallableWrite {
    position: DescriptorPosition,
    location: DescriptorLocation,
    public: CallableContractId,
    actual: CallableContractId,
    key_hash: u64,
}

// Linear scan up to `INLINE_SITE_LIMIT` (16) entries so small machines avoid
// hashing and bucket allocation; promotes to a power-of-two open-addressed
// index (`buckets`) past 16 entries, rehashing at 50% load.
#[derive(Default)]
struct PackageWriteTable {
    entries: Vec<PackageCallableWrite>,
    buckets: Vec<u32>, // Empty while inline; otherwise indices into `entries` or `EMPTY_SITE_BUCKET`.
}

impl PackageWriteTable {
    fn grow_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.max(32).next_power_of_two();
        let mask = bucket_count - 1;
        let mut buckets = vec![EMPTY_SITE_BUCKET; bucket_count];
        for (entry_index, entry) in self.entries.iter().enumerate() {
            let mut bucket_index = (entry.key_hash as usize) & mask;
            while buckets[bucket_index] != EMPTY_SITE_BUCKET {
                bucket_index = (bucket_index + 1) & mask;
            }
            buckets[bucket_index] = entry_index as u32;
        }
        self.buckets = buckets;
    }

    fn insert(
        &mut self,
        position: DescriptorPosition,
        location: DescriptorLocation,
        public: CallableContractId,
        actual: CallableContractId,
    ) -> CallableValueResult<()> {
        if self.buckets.is_empty() {
            for existing in &self.entries {
                if existing.position == position && existing.location == location {
                    return Err("package callable field has two writes at one site");
                }
            }
            if self.entries.len() < INLINE_SITE_LIMIT {
                self.entries.push(PackageCallableWrite {
                    position,
                    location,
                    public,
                    actual,
                    key_hash: 0,
                });
                return Ok(());
            }
            for entry in &mut self.entries {
                entry.key_hash = hash_write_key(entry.position, &entry.location);
            }
            self.grow_buckets((self.entries.len() + 1) * 2);
        } else if (self.entries.len() + 1) * 2 > self.buckets.len() {
            self.grow_buckets(self.buckets.len() * 2);
        }

        let key_hash = hash_write_key(position, &location);
        let mask = self.buckets.len() - 1;
        let mut bucket_index = (key_hash as usize) & mask;
        loop {
            let slot = self.buckets[bucket_index];
            if slot == EMPTY_SITE_BUCKET {
                let entry_index = self.entries.len() as u32;
                self.entries.push(PackageCallableWrite {
                    position,
                    location,
                    public,
                    actual,
                    key_hash,
                });
                self.buckets[bucket_index] = entry_index;
                return Ok(());
            }
            let existing = &self.entries[slot as usize];
            if existing.key_hash == key_hash
                && existing.position == position
                && existing.location == location
            {
                return Err("package callable field has two writes at one site");
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn admits(
        &self,
        position: DescriptorPosition,
        location: &DescriptorLocation,
        public: CallableContractId,
        actual: CallableContractId,
    ) -> bool {
        if self.buckets.is_empty() {
            return self.entries.iter().any(|existing| {
                existing.position == position
                    && existing.location == *location
                    && existing.public == public
                    && existing.actual == actual
            });
        }
        let key_hash = hash_write_key(position, location);
        let mask = self.buckets.len() - 1;
        let mut bucket_index = (key_hash as usize) & mask;
        loop {
            let slot = self.buckets[bucket_index];
            if slot == EMPTY_SITE_BUCKET {
                return false;
            }
            let existing = &self.entries[slot as usize];
            if existing.key_hash == key_hash
                && existing.position == position
                && existing.location == *location
            {
                return existing.public == public && existing.actual == actual;
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }
}

#[derive(Default)]
struct OpenedCallTable {
    entries: Vec<OpenedCall>,
    buckets: Vec<u32>, // Empty while inline (<= 16 entries); otherwise open-addressed indices into `entries`.
}

impl OpenedCallTable {
    fn grow_buckets(&mut self, min_buckets: usize) {
        let bucket_count = min_buckets.max(32).next_power_of_two();
        let mask = bucket_count - 1;
        let mut buckets = vec![EMPTY_SITE_BUCKET; bucket_count];
        for (entry_index, entry) in self.entries.iter().enumerate() {
            let mut bucket_index = (entry.operation_hash as usize) & mask;
            while buckets[bucket_index] != EMPTY_SITE_BUCKET {
                bucket_index = (bucket_index + 1) & mask;
            }
            buckets[bucket_index] = entry_index as u32;
        }
        self.buckets = buckets;
    }

    fn insert(&mut self, mut call: OpenedCall) -> CallableValueResult<()> {
        if self.buckets.is_empty() {
            if self
                .entries
                .iter()
                .any(|existing| existing.operation == call.operation)
            {
                return Err("package call has two openings");
            }
            if self.entries.len() < INLINE_SITE_LIMIT {
                self.entries.push(call);
                return Ok(());
            }
            for entry in &mut self.entries {
                entry.operation_hash = hash_operation_key(entry.operation);
            }
            self.grow_buckets((self.entries.len() + 1) * 2);
        } else if (self.entries.len() + 1) * 2 > self.buckets.len() {
            self.grow_buckets(self.buckets.len() * 2);
        }

        let operation_hash = hash_operation_key(call.operation);
        call.operation_hash = operation_hash;
        let mask = self.buckets.len() - 1;
        let mut bucket_index = (operation_hash as usize) & mask;
        loop {
            let slot = self.buckets[bucket_index];
            if slot == EMPTY_SITE_BUCKET {
                let entry_index = self.entries.len() as u32;
                self.entries.push(call);
                self.buckets[bucket_index] = entry_index;
                return Ok(());
            }
            let existing = &self.entries[slot as usize];
            if existing.operation == call.operation {
                return Err("package call has two openings");
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn get(&self, operation: OperationId) -> Option<&OpenedCall> {
        if self.buckets.is_empty() {
            return self
                .entries
                .iter()
                .find(|existing| existing.operation == operation);
        }
        let operation_hash = hash_operation_key(operation);
        let mask = self.buckets.len() - 1;
        let mut bucket_index = (operation_hash as usize) & mask;
        loop {
            let slot = self.buckets[bucket_index];
            if slot == EMPTY_SITE_BUCKET {
                return None;
            }
            let existing = &self.entries[slot as usize];
            if existing.operation == operation {
                return Some(existing);
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }
}

#[derive(Default)]
pub struct PackageCallableSites {
    writes: PackageWriteTable,
    calls: OpenedCallTable,
}

struct OpenedCall {
    operation: OperationId,
    operation_hash: u64, // Populated lazily when `OpenedCallTable` promotes past 16 entries.
    contract: CallableContractId,
    admitted: Vec<CallableContractId>, // Sorted deduplicated concrete contracts admitted at this call.
    stored_arguments: Vec<Option<StructuralTypeId>>, // Parallel to `contract`'s structural parameters.
}

impl PackageCallableSites {
    pub fn record_field(
        &mut self,
        types: &[StructuralTypeDeclaration],
        position: DescriptorPosition,
        record: &terminal_psi::StructuralOperationResult,
        field: StructuralFieldId,
        actual: &terminal_psi::StructuralFieldType,
    ) -> CallableValueResult<()> {
        self.stored_field(
            types,
            position,
            (record.place, record.structural_type),
            (&[], field),
            actual,
        )
    }

    /// Retain the concrete contract only for the exact write whose package
    /// receipt admitted this callable field. This records a type transition;
    /// the ordinary storage equations still recover the descriptor itself.
    pub fn stored_field(
        &mut self,
        types: &[StructuralTypeDeclaration],
        position: DescriptorPosition,
        (destination, root): (PlaceId, StructuralTypeId),
        (path, field): (&[terminal_psi::StructuralPathSegment], StructuralFieldId),
        actual: &terminal_psi::StructuralFieldType,
    ) -> CallableValueResult<()> {
        let Some(ScalarType::Callable(actual)) = actual.scalar_type() else {
            return Ok(());
        };
        let declaration = crate::projected_field_declaration(types.iter(), root, path, field)
            .ok_or("package callable write names an absent field")?;
        let Some(ScalarType::Callable(public)) = declaration.field_type.scalar_type() else {
            return Err("package callable write names a non-callable field");
        };
        if actual != public {
            let location = crate::descriptor_lifetimes::descriptor_location(
                types,
                destination,
                root,
                path,
                Some(field),
            )
            .ok_or("package callable write has no storage path")?;
            self.writes.insert(position, location, public, actual)?;
        }
        Ok(())
    }

    pub fn opened_call(
        &mut self,
        catalog: &TerminalCallableCatalog,
        operation: OperationId,
        contract: CallableContractId,
        mut admitted: Vec<CallableContractId>,
        arguments: impl IntoIterator<Item = (usize, StructuralTypeId)>,
    ) -> CallableValueResult<()> {
        let interface = catalog
            .contract(contract)
            .ok_or("package call lacks its opened contract")?;
        let mut stored_arguments = vec![None; interface.structural_parameters.len()];
        for (parameter_index, public) in arguments {
            let formal = interface
                .structural_parameters
                .get(parameter_index)
                .ok_or("package call names an absent parameter")?;
            if (formal.access == StructuralAccess::Owned && formal.structural_type != public)
                || stored_arguments[parameter_index].replace(public).is_some()
            {
                return Err("package call names an invalid opened argument");
            }
        }
        if admitted.len() > 1 {
            if !admitted.is_sorted() {
                admitted.sort_unstable();
            }
            admitted.dedup();
        }
        self.calls.insert(OpenedCall {
            operation,
            operation_hash: 0,
            contract,
            admitted,
            stored_arguments,
        })
    }

    pub(super) fn admits_write(
        &self,
        position: DescriptorPosition,
        location: &DescriptorLocation,
        public: CallableContractId,
        actual: CallableContractId,
    ) -> bool {
        self.writes.admits(position, location, public, actual)
    }

    fn call(&self, invocation: &CallableInvocation) -> Option<&OpenedCall> {
        let CallableInvocationTarget::Value(_, contract) = invocation.target else {
            return None;
        };
        let call = self.calls.get(invocation.operation?)?;
        (call.contract == contract).then_some(call)
    }

    pub(super) fn admits_descriptor(
        &self,
        invocation: &CallableInvocation,
        actual: CallableContractId,
    ) -> bool {
        self.call(invocation).is_some_and(|call| {
            if call.admitted.len() <= 8 {
                call.admitted.contains(&actual)
            } else {
                call.admitted.binary_search(&actual).is_ok()
            }
        })
    }

    pub(super) fn stored_argument(
        &self,
        invocation: &CallableInvocation,
        index: usize,
    ) -> Option<StructuralTypeId> {
        self.call(invocation)?
            .stored_arguments
            .get(index)
            .copied()
            .flatten()
    }
}

pub fn opened_stored_callable_definition(
    types: &[StructuralTypeDeclaration],
    flow: &DescriptorMachine,
    position: DescriptorPosition,
    value: ValueId,
) -> CallableValueResult<CallableDefinition> {
    let Some(CallableDefinition::Stored { location, .. }) =
        stored_callable_definition(flow, position, value)
    else {
        return Err("package descriptor projection lost its storage origin");
    };
    let root = *flow
        .place_types
        .get(&location.root)
        .ok_or("package descriptor has no storage root")?;
    let path = crate::descriptor_lifetimes::descriptor_path(types, root, &location.path)
        .ok_or("package descriptor has an invalid storage path")?;
    let Some(ScalarType::Callable(stored)) =
        crate::runtime_structural_field(types.iter(), root, &path)
            .and_then(|field| field.field_type.scalar_type())
    else {
        return Err("package descriptor has no public storage contract");
    };
    Ok(CallableDefinition::Stored {
        position,
        location,
        storage_contract: Some(stored),
    })
}

#[cfg(test)]
mod tests {
    use super::{OpenedCall, OpenedCallTable, PackageWriteTable};
    use crate::descriptor_lifetimes::DescriptorLocation;
    use semantic_vocabulary::{BlockId, CallableContractId, OperationId, PlaceId};

    #[test]
    fn write_and_call_tables_promote_past_inline_limit_and_reject_duplicates() {
        let block = BlockId::new(1).expect("nonzero block id");
        let mut writes = PackageWriteTable::default();
        for site_index in (0u64..40u64).rev() {
            let position = (block, site_index as u32);
            let location = DescriptorLocation {
                root: PlaceId::new(site_index + 1).expect("nonzero place id"),
                path: Vec::new(),
            };
            let public = CallableContractId::new(100 + site_index).expect("nonzero contract id");
            let actual = CallableContractId::new(200 + site_index).expect("nonzero contract id");
            assert!(
                writes
                    .insert(position, location.clone(), public, actual)
                    .is_ok()
            );
            assert!(writes.insert(position, location, public, actual).is_err());
        }
        assert!(!writes.buckets.is_empty());
        for site_index in 0u64..40u64 {
            let position = (block, site_index as u32);
            let location = DescriptorLocation {
                root: PlaceId::new(site_index + 1).expect("nonzero place id"),
                path: Vec::new(),
            };
            let public = CallableContractId::new(100 + site_index).expect("nonzero contract id");
            let actual = CallableContractId::new(200 + site_index).expect("nonzero contract id");
            assert!(writes.admits(position, &location, public, actual));
            assert!(!writes.admits(position, &location, actual, public));
        }

        let mut calls = OpenedCallTable::default();
        for op_index in (1u64..=40u64).rev() {
            let operation = OperationId::new(op_index).expect("nonzero operation id");
            let contract = CallableContractId::new(300 + op_index).expect("nonzero contract id");
            let admitted = CallableContractId::new(400 + op_index).expect("nonzero contract id");
            let call = OpenedCall {
                operation,
                operation_hash: 0,
                contract,
                admitted: vec![admitted],
                stored_arguments: Vec::new(),
            };
            assert!(calls.insert(call).is_ok());
            let duplicate = OpenedCall {
                operation,
                operation_hash: 0,
                contract,
                admitted: Vec::new(),
                stored_arguments: Vec::new(),
            };
            assert!(calls.insert(duplicate).is_err());
        }
        assert!(!calls.buckets.is_empty());
        for op_index in 1u64..=40u64 {
            let operation = OperationId::new(op_index).expect("nonzero operation id");
            let found = calls.get(operation).expect("opened call");
            assert_eq!(
                found.contract,
                CallableContractId::new(300 + op_index).expect("nonzero contract id")
            );
        }
        assert!(
            calls
                .get(OperationId::new(999).expect("nonzero operation id"))
                .is_none()
        );
    }
}
