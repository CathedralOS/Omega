// We execute admitted `calloc`, `free`, and `memset` operations
// (`AllocationImport`, `AllocationValues`) over invocation-owned virtual
// storage, and serve linear-memory page growth for Wasm targets.
//
// Emulated addresses start at 16, advance by 16-byte-aligned extents, and never
// recycle so a retired address cannot accidentally free a replacement
// allocation. `allocations` stays sorted by `address` with disjoint spans for
// binary-search range resolution; an empty range at a shared endpoint belongs to
// an exact-base allocation when one exists rather than the preceding
// allocation's end. Bytes are zeroed on creation, retained until `free`, and
// never expose a host pointer.

// The same ledger tracks opaque host addresses returned by native imports
// (`admit_host_address`) so emulated and host address spaces never overlap. A
// host address may be stored, copied, compared, and passed back to a native
// import, but never resolved as interpreter storage: one inside the emulated
// span is refused, and no emulated allocation may overlap a recorded host
// address.

// When bound to an invocation account (`charge_to`), each allocation reserves
// one ledger cell (retained permanently because addresses never recycle) plus
// its byte count (released on `free`). A `calloc` the account cannot cover
// returns null as an exhausted heap would; only a charged ledger serves
// contained execution.

mod admission;
mod backing;
pub(in crate::execution::host_imports) use backing::AllocationStorage;

use super::super::TerminalRuntimeError;
use calling_conventions::BoundaryCallingApplication;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
use std::sync::{Arc, Mutex};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryStorageBuffer, TerminalEffect, TerminalEffectHandler, TerminalEffectRejection,
    TerminalEffectResult, TerminalImportAdapter, TerminalImportSignature, TerminalProgram,
    TerminalScalarValue, TerminalStorageContents,
};
use terminal_psi::BoundaryMachineDeclaration;

#[derive(Clone, Copy)]
enum AllocationOperation {
    Allocate,
    Release,
    Initialize,
}

struct Allocation {
    address: u64, // 16-byte-aligned virtual base (or 64 KiB Wasm page base); never recycled.
    length: u64,
    issuer: u64,
    backing: terminal_interpreter::TerminalProviderBacking,
    charge: Option<build_model::accounting::EvaluationStorageLease>, // Holds 1 ledger cell forever and `length` bytes until release().
}

#[derive(Default)]
pub(in crate::execution::host_imports) struct AllocationValues {
    allocations: Vec<Allocation>, // Sorted by `address` with disjoint spans for binary-search lookup.
    next_address: u64, // Monotonic watermark for emulated calloc addresses (>= 16 once used).
    wasm_next_page: u64, // Next 64 KiB Wasm linear-memory page; page 0 is reserved.
    host_addresses: Vec<u64>, // Sorted unique non-zero opaque host addresses, disjoint from emulated spans.
    account: Option<build_model::accounting::EvaluationInvocationAccount>,
}

impl AllocationValues {
    pub(in crate::execution::host_imports) fn charge_to(
        &mut self,
        account: build_model::accounting::EvaluationInvocationAccount,
    ) {
        self.account = Some(account);
    }

    pub(in crate::execution::host_imports) fn charged(&self) -> bool {
        self.account.is_some()
    }

    fn host_range_overlaps(&self, start: u64, end: u64) -> bool {
        if start >= end {
            return false;
        }
        let Some(&first) = self.host_addresses.first() else {
            return false;
        };
        if first >= start {
            return first < end;
        }
        let last_index = self.host_addresses.len() - 1;
        if last_index == 0 {
            return false;
        }
        let last = self.host_addresses[last_index];
        if last < start {
            return false;
        }
        if last_index <= 1 {
            return last < end;
        }
        let entry_index =
            1 + self.host_addresses[1..last_index].partition_point(|&address| address < start);
        self.host_addresses[entry_index] < end
    }

    fn emulated_range_overlaps(&self, start: u64, end: u64) -> bool {
        if start >= end || self.allocations.is_empty() {
            return false;
        }
        let insertion_index = self
            .allocations
            .partition_point(|allocation| allocation.address < start);
        if let Some(previous) = insertion_index
            .checked_sub(1)
            .and_then(|index| self.allocations.get(index))
        {
            let previous_end = previous.address.saturating_add(previous.length.max(1));
            if previous_end > start {
                return true;
            }
        }
        if let Some(next) = self.allocations.get(insertion_index)
            && next.address < end
        {
            return true;
        }
        false
    }

    fn insert_allocation_sorted(&mut self, allocation: Allocation) {
        let insert_at = match self.allocations.last() {
            None => 0,
            Some(last) if last.address < allocation.address => self.allocations.len(),
            Some(_) => self
                .allocations
                .partition_point(|existing| existing.address < allocation.address),
        };
        self.allocations.insert(insert_at, allocation);
    }

    // Both `allocate` and `wasm_grow_pages` insert into `allocations` in
    // strictly increasing address order with disjoint spans, so a range can
    // belong only to the last allocation that starts at or below its base.
    fn backing_for_range(&self, base: u64, length: u64) -> Option<&Allocation> {
        let end = base.checked_add(length)?;
        let first = self.allocations.first()?;
        if base < first.address {
            return None;
        }
        let last_index = self.allocations.len() - 1;
        let candidate_index = if last_index == 0 {
            0
        } else if base >= self.allocations[last_index].address {
            last_index
        } else if last_index <= 1 {
            0
        } else {
            self.allocations[1..last_index].partition_point(|allocation| allocation.address <= base)
        };
        let allocation = &self.allocations[candidate_index];
        let allocation_end = allocation.address + allocation.length;
        ((allocation.address == base && length <= allocation.length)
            || (base < allocation_end && end <= allocation_end))
            .then_some(allocation)
    }

    pub(in crate::execution::host_imports) fn allocate(
        &mut self,
        count: u64,
        width: u64,
        issuer: u64,
    ) -> Result<u64, TerminalEffectRejection> {
        self.allocate_aligned(count, width, 16, issuer)
    }

    pub(in crate::execution::host_imports) fn allocate_aligned(
        &mut self,
        count: u64,
        width: u64,
        align: u64,
        issuer: u64,
    ) -> Result<u64, TerminalEffectRejection> {
        let Some(length) = count.checked_mul(width) else {
            return Ok(0);
        };
        let Ok(capacity) = usize::try_from(length) else {
            return Ok(0);
        };
        let align = align.max(16);
        debug_assert!(align.is_power_of_two());
        let mask = align - 1;
        let Some(address) = self
            .next_address
            .max(align)
            .checked_add(mask)
            .map(|start| start & !mask)
        else {
            return Ok(0);
        };
        let Some(next) = address
            .checked_add(length.max(1))
            .and_then(|end| end.checked_add(mask))
            .map(|end| end & !mask)
        else {
            return Ok(0);
        };
        if self.host_range_overlaps(address, next) {
            return Err(TerminalEffectRejection::new(
                "emulated allocation would cover an opaque host address",
            ));
        }
        if self.emulated_range_overlaps(address, next) {
            return Err(TerminalEffectRejection::new(
                "emulated allocation would overlap an existing virtual allocation",
            ));
        }
        let charge = match &self.account {
            Some(account) => match account.reserve_storage(1, length) {
                Ok(lease) => Some(lease),
                Err(_) => return Ok(0),
            },
            None => None,
        };
        let mut bytes = Vec::new();
        if self.allocations.try_reserve(1).is_err() || bytes.try_reserve_exact(capacity).is_err() {
            return Ok(0);
        }
        bytes.resize(capacity, 0);
        self.insert_allocation_sorted(Allocation {
            address,
            length,
            issuer,
            backing: terminal_interpreter::TerminalProviderBacking::new(bytes),
            charge,
        });
        self.next_address = next;
        Ok(address)
    }

    pub(in crate::execution::host_imports) fn wasm_grow_pages(
        &mut self,
        delta_pages: u64,
        is_32bit: bool,
        issuer: u64,
    ) -> Result<i64, TerminalEffectRejection> {
        // Page 0 (`0..65536`) is reserved for Wasm linear memory guard / shadow stack so
        // `old_pages >= 1` always holds for `Wasm32WasiVirtualMemory` / `Wasm64WasiVirtualMemory`.
        let old_pages = self.wasm_next_page.max(1);
        if delta_pages == 0 {
            self.wasm_next_page = old_pages;
            return i64::try_from(old_pages)
                .map_err(|_| TerminalEffectRejection::new("wasm page count overflow"));
        }
        let Some(new_pages) = old_pages.checked_add(delta_pages) else {
            return Ok(-1);
        };
        let max_pages = if is_32bit { 4096u64 } else { 65536u64 };
        if new_pages > max_pages {
            return Ok(-1);
        }
        let Some(length) = delta_pages.checked_mul(65536) else {
            return Ok(-1);
        };
        let Ok(capacity) = usize::try_from(length) else {
            return Ok(-1);
        };
        let Some(address) = old_pages.checked_mul(65536) else {
            return Ok(-1);
        };
        let Some(end) = address.checked_add(length) else {
            return Ok(-1);
        };
        if self.host_range_overlaps(address, end) {
            return Err(TerminalEffectRejection::new(
                "wasm memory growth would cover an opaque host address",
            ));
        }
        if self.emulated_range_overlaps(address, end) {
            return Err(TerminalEffectRejection::new(
                "wasm memory growth would overlap an existing emulated allocation",
            ));
        }
        let charge = match &self.account {
            Some(account) => match account.reserve_storage(1, length) {
                Ok(lease) => Some(lease),
                Err(_) => return Ok(-1),
            },
            None => None,
        };
        let mut bytes = Vec::new();
        if self.allocations.try_reserve(1).is_err() || bytes.try_reserve_exact(capacity).is_err() {
            return Ok(-1);
        }
        bytes.resize(capacity, 0);
        self.insert_allocation_sorted(Allocation {
            address,
            length,
            issuer,
            backing: terminal_interpreter::TerminalProviderBacking::new(bytes),
            charge,
        });
        self.wasm_next_page = new_pages;
        Ok(old_pages as i64)
    }

    pub(in crate::execution::host_imports) fn read_backing_bytes(
        &self,
        address: u64,
        len: usize,
    ) -> Result<Option<Vec<u8>>, TerminalEffectRejection> {
        let len_u64 = u64::try_from(len)
            .map_err(|_| TerminalEffectRejection::new("allocation read length overflow"))?;
        let Some(allocation) = self.backing_for_range(address, len_u64) else {
            return Ok(None);
        };
        let offset = usize::try_from(address - allocation.address)
            .map_err(|_| TerminalEffectRejection::new("allocation read offset overflow"))?;
        allocation.backing.read_slice(offset, len).map(Some)
    }

    pub(in crate::execution::host_imports) fn write_backing_bytes(
        &self,
        address: u64,
        bytes: &[u8],
    ) -> Result<bool, TerminalEffectRejection> {
        let len_u64 = u64::try_from(bytes.len())
            .map_err(|_| TerminalEffectRejection::new("allocation write length overflow"))?;
        let Some(allocation) = self.backing_for_range(address, len_u64) else {
            return Ok(false);
        };
        let offset = usize::try_from(address - allocation.address)
            .map_err(|_| TerminalEffectRejection::new("allocation write offset overflow"))?;
        allocation.backing.write_slice(offset, bytes)?;
        Ok(true)
    }

    // Null names no storage, so it carries no provenance either way.
    pub(in crate::execution::host_imports) fn admit_host_address(
        &mut self,
        address: u64,
    ) -> Result<(), TerminalEffectRejection> {
        if address == 0 {
            return Ok(());
        }
        let insert_at = match self.host_addresses.last() {
            None => 0,
            Some(&last) if last < address => self.host_addresses.len(),
            Some(&last) if last == address => return Ok(()),
            Some(_) => {
                let first = self.host_addresses[0];
                if address < first {
                    0
                } else if address == first {
                    return Ok(());
                } else {
                    let last_index = self.host_addresses.len() - 1;
                    if last_index <= 1 {
                        1
                    } else {
                        match self.host_addresses[1..last_index].binary_search(&address) {
                            Ok(_) => return Ok(()),
                            Err(offset) => offset + 1,
                        }
                    }
                }
            }
        };
        if (16..self.next_address).contains(&address)
            || self.emulated_range_overlaps(address, address.saturating_add(1))
        {
            return Err(TerminalEffectRejection::new(
                "native import returned an address inside the emulated allocation span",
            ));
        }
        self.host_addresses.insert(insert_at, address);
        Ok(())
    }

    pub(in crate::execution::host_imports) fn is_host_address(&self, address: u64) -> bool {
        if address == 0 {
            return true;
        }
        let Some(&first) = self.host_addresses.first() else {
            return false;
        };
        if address < first {
            return false;
        }
        if address == first {
            return true;
        }
        let last_index = self.host_addresses.len() - 1;
        if last_index == 0 {
            return false;
        }
        let last = self.host_addresses[last_index];
        if address > last {
            return false;
        }
        if address == last {
            return true;
        }
        if last_index <= 1 {
            return false;
        }
        self.host_addresses[1..last_index]
            .binary_search(&address)
            .is_ok()
    }

    pub(in crate::execution::host_imports) fn release(
        &mut self,
        address: u64,
    ) -> Result<(), TerminalEffectRejection> {
        if address == 0 {
            return Ok(());
        }
        let position = find_allocation_by_address(&self.allocations, address).ok_or_else(|| {
            TerminalEffectRejection::new("free address belongs to no allocation in this instance")
        })?;
        let allocation = &mut self.allocations[position];
        allocation.backing.retire()?;
        if let Some(charge) = &mut allocation.charge {
            charge.shrink(0, allocation.length).map_err(|_| {
                TerminalEffectRejection::new("allocation charge was already released")
            })?;
        }
        Ok(())
    }

    pub(in crate::execution::host_imports) fn release_mapping(
        &mut self,
        address: u64,
        length: u64,
    ) -> Result<(), TerminalEffectRejection> {
        let position = find_allocation_by_address(&self.allocations, address).ok_or_else(|| {
            TerminalEffectRejection::new("munmap address belongs to no allocation in this instance")
        })?;
        let allocation = &mut self.allocations[position];
        if allocation.length != length {
            return Err(TerminalEffectRejection::new(
                "munmap length differs from the mapped allocation extent",
            ));
        }
        allocation.backing.retire()?;
        if let Some(charge) = &mut allocation.charge {
            charge.shrink(0, allocation.length).map_err(|_| {
                TerminalEffectRejection::new("allocation charge was already released")
            })?;
        }
        Ok(())
    }
}

fn find_allocation_by_address(allocations: &[Allocation], address: u64) -> Option<usize> {
    let last_index = allocations.len().checked_sub(1)?;
    let last = allocations[last_index].address;
    if address > last {
        return None;
    }
    if address == last {
        return Some(last_index);
    }
    if last_index == 0 {
        return None;
    }
    let first = allocations[0].address;
    if address < first {
        return None;
    }
    if address == first {
        return Some(0);
    }
    if last_index <= 1 {
        return None;
    }
    allocations[1..last_index]
        .binary_search_by_key(&address, |value| value.address)
        .ok()
        .map(|offset| offset + 1)
}

pub(in crate::execution::host_imports) struct AllocationImport {
    boundary: semantic_vocabulary::BoundaryMachineId,
    signature: TerminalImportSignature,
    operation: AllocationOperation,
    location: admission::AddressLocation,
    values: Arc<Mutex<AllocationValues>>,
}

impl AllocationImport {
    pub(in crate::execution::host_imports) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        application: Option<&BoundaryCallingApplication>,
        values: Arc<Mutex<AllocationValues>>,
        emulates_allocation: bool,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(operation) = admission::select(binding)? else {
            return Ok(None);
        };
        // Without an emulated `calloc`, every address `free` or `memset`
        // receives came from the host, so the native import must take it.
        if !emulates_allocation && !matches!(operation, AllocationOperation::Allocate) {
            return Ok(None);
        }
        let signature = TerminalImportSignature::from(declaration);
        if matches!(operation, AllocationOperation::Initialize)
            && declaration.parameter_order.first()
                == Some(&terminal_psi::BoundaryParameterKind::Structural)
            && signature
                .structural_parameters
                .first()
                .is_some_and(|parameter| {
                    parameter.access == terminal_psi::StructuralAccess::MutableBorrow
                })
        {
            return Ok(None);
        }
        let location = admission::validate(
            program,
            declaration,
            binding,
            application,
            &signature,
            operation,
        )?;
        Ok(Some(Self {
            boundary: declaration.id,
            signature,
            operation,
            location,
            values,
        }))
    }
}

impl TerminalImportAdapter for AllocationImport {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    // Emulated storage is bounded only when the ledger charges an account.
    fn serves_contained_execution(&self) -> bool {
        self.values.lock().is_ok_and(|values| values.charged())
    }
}

impl TerminalEffectHandler for AllocationImport {
    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _arguments: &[terminal_interpreter::TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary == self.boundary
                && matches!(self.location, admission::AddressLocation::OwnedArgument(_))
            {
                &[0]
            } else {
                &[]
            },
        }
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (byte_buffers, storage) = memory.into_buffers()?;
        let invalid =
            super::super::refusal("allocation arguments do not match the expected signature");
        let call = super::super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !byte_buffers.is_empty()
            || call.byte_sequence_arguments.len() != call.structural_arguments.len()
            || call.byte_sequence_arguments.iter().any(Option::is_some)
        {
            return Err(invalid());
        }
        let mut values = self
            .values
            .lock()
            .map_err(|_| TerminalEffectRejection::new("allocation lifecycle store was poisoned"))?;
        let address_bits = match &self.signature.result {
            terminal_psi::BoundaryMachineResult::Scalar(scalar) => match scalar.scalar_type {
                semantic_vocabulary::ScalarType::Integer(int) if int.is_address() => {
                    int.bits().unwrap_or(64)
                }
                semantic_vocabulary::ScalarType::UnsizedBoolean
                | semantic_vocabulary::ScalarType::BooleanBits(_)
                | semantic_vocabulary::ScalarType::Integer(_)
                | semantic_vocabulary::ScalarType::IeeeFloat(_)
                | semantic_vocabulary::ScalarType::Callable(_) => 64,
            },
            terminal_psi::BoundaryMachineResult::Unit
            | terminal_psi::BoundaryMachineResult::Structural(_) => 64,
        };
        let address_type = IntegerType::address(address_bits).map_err(|_| invalid())?;
        match self.operation {
            AllocationOperation::Allocate => {
                let unsigned =
                    IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?;
                let [
                    TerminalScalarValue::Integer {
                        scalar_type: first,
                        value: IntegerValue::Unsigned(count),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: second,
                        value: IntegerValue::Unsigned(width),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *first != unsigned
                    || *second != unsigned
                    || !call.structural_arguments.is_empty()
                    || !storage.is_empty()
                {
                    return Err(invalid());
                }
                let count = u64::try_from(*count).map_err(|_| invalid())?;
                let width = u64::try_from(*width).map_err(|_| invalid())?;
                let minted = TerminalScalarValue::Integer {
                    scalar_type: address_type,
                    value: IntegerValue::Unsigned(u128::from(values.allocate(
                        count,
                        width,
                        call.boundary.get(),
                    )?)),
                };
                Ok(match &self.location {
                    admission::AddressLocation::RecordResult(structural_type, path) => {
                        TerminalEffectResult::Aggregate(
                            terminal_interpreter::TerminalAggregateValue::from_scalars(
                                *structural_type,
                                None,
                                vec![(path.clone(), minted)],
                            ),
                        )
                    }
                    admission::AddressLocation::BareScalar
                    | admission::AddressLocation::OwnedArgument(_) => {
                        TerminalEffectResult::Scalar(minted)
                    }
                })
            }
            AllocationOperation::Release => {
                let pointer = if let admission::AddressLocation::OwnedArgument(path) =
                    &self.location
                {
                    let [TerminalBoundaryStorageBuffer::Structural(buffer)] = storage else {
                        return Err(invalid());
                    };
                    let [argument] = call.structural_arguments else {
                        return Err(invalid());
                    };
                    let [cell] = buffer.values() else {
                        return Err(invalid());
                    };
                    if !call.arguments.is_empty()
                        || buffer.argument_index() != 0
                        || buffer.access() != terminal_psi::StructuralAccess::Owned
                        || buffer.structural_type()
                            != self.signature.structural_parameters[0].structural_type
                        || buffer.structural_type() != argument.structural_type
                        || cell.path != *path
                    {
                        return Err(invalid());
                    }
                    let TerminalStorageContents::Scalar {
                        value,
                        stored_scalar,
                    } = &cell.contents
                    else {
                        return Err(invalid());
                    };
                    if *stored_scalar != semantic_vocabulary::ScalarType::Integer(address_type) {
                        return Err(invalid());
                    }
                    value
                } else {
                    let [pointer] = call.arguments else {
                        return Err(invalid());
                    };
                    if !call.structural_arguments.is_empty() || !storage.is_empty() {
                        return Err(invalid());
                    }
                    pointer
                };
                let TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(address),
                } = *pointer
                else {
                    return Err(invalid());
                };
                if scalar_type != address_type
                    || !address_type.admits(IntegerValue::Unsigned(address))
                {
                    return Err(invalid());
                }
                values.release(u64::try_from(address).map_err(|_| invalid())?)?;
                Ok(TerminalEffectResult::Unit)
            }
            AllocationOperation::Initialize => {
                let [
                    TerminalScalarValue::Integer {
                        scalar_type: fill_type,
                        value: IntegerValue::Signed(fill),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: length_type,
                        value: IntegerValue::Unsigned(length),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                let signed = IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
                let unsigned =
                    IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?;
                if *fill_type != signed || *length_type != unsigned {
                    return Err(invalid());
                }
                let length = u64::try_from(*length).map_err(|_| invalid())?;
                let admission::AddressLocation::OwnedArgument(path) = &self.location else {
                    return Err(invalid());
                };
                let [TerminalBoundaryStorageBuffer::Structural(buffer)] = storage else {
                    return Err(invalid());
                };
                let [argument] = call.structural_arguments else {
                    return Err(invalid());
                };
                let [cell] = buffer.values() else {
                    return Err(invalid());
                };
                if buffer.argument_index() != 0
                    || buffer.access() != terminal_psi::StructuralAccess::Owned
                    || buffer.structural_type()
                        != self.signature.structural_parameters[0].structural_type
                    || buffer.structural_type() != argument.structural_type
                    || cell.path != *path
                {
                    return Err(invalid());
                }
                let TerminalStorageContents::Scalar {
                    value,
                    stored_scalar,
                } = &cell.contents
                else {
                    return Err(invalid());
                };
                if *stored_scalar != semantic_vocabulary::ScalarType::Integer(address_type) {
                    return Err(invalid());
                }
                let TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(address),
                } = *value
                else {
                    return Err(invalid());
                };
                if scalar_type != address_type
                    || !address_type.admits(IntegerValue::Unsigned(address))
                    || *fill != 0
                {
                    return Err(invalid());
                }
                let address = u64::try_from(address).map_err(|_| invalid())?;
                let Some(allocation) = values.backing_for_range(address, length) else {
                    return Err(invalid());
                };
                allocation.backing.byte_count()?;
                Ok(TerminalEffectResult::Reference(
                    terminal_interpreter::TerminalReferenceResult {
                        referent: terminal_interpreter::TerminalReferencePayload::Zeroed,
                        references: Vec::new(),
                    },
                ))
            }
        }
    }
}

pub(in crate::execution::host_imports) fn emulates_allocation(
    binding: &NormalizedForeignCallBinding,
) -> Result<bool, TerminalRuntimeError> {
    Ok(matches!(
        admission::select(binding)?,
        Some(AllocationOperation::Allocate)
    ))
}

#[cfg(test)]
mod tests {
    use super::AllocationValues;

    #[test]
    fn empty_ranges_choose_the_exact_allocation_not_its_neighbor() {
        let mut values = AllocationValues::default();
        let first = values.allocate(1, 16, 7).unwrap();
        let second = values.allocate(1, 16, 7).unwrap();
        assert_eq!(second, first + 16);
        assert_eq!(values.backing_for_range(second, 0).unwrap().address, second);
        let empty = values.allocate(0, 1, 7).unwrap();
        assert_eq!(values.backing_for_range(empty, 0).unwrap().address, empty);
        assert!(values.backing_for_range(empty, 1).is_none());
        assert!(values.backing_for_range(first + 1, 32).is_none());
        assert!(values.backing_for_range(u64::MAX, 1).is_none());
    }

    #[test]
    fn interior_ranges_resolve_to_their_own_allocation_only() {
        let mut values = AllocationValues::default();
        let first = values.allocate(4, 8, 7).unwrap();
        let second = values.allocate(1, 24, 7).unwrap();
        let third = values.allocate(1, 16, 7).unwrap();
        let owner = |base, length| {
            values
                .backing_for_range(base, length)
                .map(|allocation| allocation.address)
        };
        assert_eq!(owner(first + 8, 24), Some(first));
        assert_eq!(owner(second + 4, 20), Some(second));
        assert_eq!(owner(third + 15, 1), Some(third));
        assert_eq!(owner(second + 4, 21), None);
        assert_eq!(owner(first + 24, 16), None);
        assert_eq!(owner(third + 16, 0), None);
        assert_eq!(owner(8, 0), None);
    }

    #[test]
    fn calloc_retains_exact_zeroed_backing() {
        let mut values = AllocationValues::default();
        let address = values.allocate(3, 8, 7).unwrap();
        assert_ne!(address, 0);
        assert_eq!(address % 16, 0);
        assert_eq!(values.allocations[0].length, 24);
        assert_eq!(values.allocations[0].issuer, 7);
        assert_eq!(values.allocations[0].backing.retire().unwrap(), vec![0; 24]);
        assert!(values.release(address).is_err());
    }

    #[test]
    fn free_invalidates_retained_handles_without_recycling_addresses() {
        let mut values = AllocationValues::default();
        let first = values.allocate(1, 16, 7).unwrap();
        let retained = values.allocations[0].backing.clone();
        values.release(first).unwrap();
        assert!(retained.retire().is_err());
        assert!(values.release(first).is_err());
        let second = values.allocate(1, 16, 7).unwrap();
        assert!(second >= first + 16);
        assert!(values.release(second).is_ok());
    }

    #[test]
    fn host_and_emulated_addresses_never_share_a_value() {
        let mut values = AllocationValues::default();
        let emulated = values.allocate(1, 16, 7).unwrap();
        assert!(values.admit_host_address(emulated).is_err());
        assert!(values.admit_host_address(emulated + 8).is_err());
        assert!(!values.is_host_address(emulated));
        let host = emulated + 64;
        values.admit_host_address(host).unwrap();
        values.admit_host_address(host).unwrap();
        values.admit_host_address(host + 128).unwrap();
        values.admit_host_address(host + 32).unwrap();
        assert!(values.is_host_address(0));
        assert!(values.is_host_address(host));
        assert!(values.is_host_address(host + 32));
        assert!(values.is_host_address(host + 128));
        assert!(!values.is_host_address(host + 16));
        assert!(values.allocate(4, 16, 7).is_err());
        assert!(values.release(host).is_err());
    }

    #[test]
    fn overflow_and_unknown_free_do_not_discard_other_allocations() {
        let mut values = AllocationValues::default();
        let address = values.allocate(1, 16, 7).unwrap();
        assert_eq!(values.allocate(u64::MAX, 2, 7).unwrap(), 0);
        assert!(values.release(address + 1).is_err());
        assert!(values.release(0).is_ok());
        assert_eq!(values.allocations.len(), 1);
        assert!(values.release(address).is_ok());
    }

    fn account(payload_bytes: u64) -> build_model::accounting::EvaluationInvocationAccount {
        use build_model::accounting::BuildEvaluationSponsor;
        use build_model::contracts::{
            BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
            TerminalStorageScheduleIdentity,
        };
        let sponsor = BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(1_000, 1, 1, 1, 8, payload_bytes, 1, 1).unwrap(),
            EvaluationMeasurementIdentity::TerminalPsi {
                work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
                storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
            },
        )
        .unwrap();
        sponsor
            .begin_invocation(sponsor.measurement(), 1_000)
            .unwrap()
    }

    // A charged ledger returns null once the account cannot cover a request,
    // gets the bytes back on `free`, and keeps one cell per entry because
    // addresses never recycle.
    #[test]
    fn a_charged_ledger_bounds_live_allocation_by_its_account() {
        let mut values = AllocationValues::default();
        assert!(!values.charged());
        values.charge_to(account(64));
        assert!(values.charged());
        let first = values.allocate(1, 48, 7).unwrap();
        assert_ne!(first, 0);
        assert_eq!(values.allocate(1, 48, 7).unwrap(), 0);
        assert_eq!(values.allocations.len(), 1);
        values.release(first).unwrap();
        let second = values.allocate(1, 48, 7).unwrap();
        assert_ne!(second, 0);
        values.release(second).unwrap();
        for _ in 0..6 {
            let address = values.allocate(1, 1, 7).unwrap();
            assert_ne!(address, 0);
            values.release(address).unwrap();
        }
        assert_eq!(
            values.allocate(1, 1, 7).unwrap(),
            0,
            "every retained entry holds a cell"
        );
    }

    #[test]
    fn mixed_wasm_growth_and_calloc_preserve_sorted_disjoint_and_host_address_invariants() {
        let mut values = AllocationValues::default();
        // Grow Wasm linear memory first (`0x10000..0x20000`), then allocate
        // via `calloc` (`16..48`); the ledger must remain sorted and resolve both.
        let old_pages = values.wasm_grow_pages(1, true, 1).unwrap();
        assert_eq!(old_pages, 1);
        let wasm_base = 65536u64;
        let calloc_base = values.allocate(1, 32, 2).unwrap();
        assert_eq!(calloc_base, 16);
        assert!(
            values
                .allocations
                .windows(2)
                .all(|pair| pair[0].address < pair[1].address),
            "allocations must remain strictly sorted"
        );
        assert_eq!(
            values.backing_for_range(calloc_base, 32).unwrap().address,
            calloc_base
        );
        assert_eq!(
            values
                .backing_for_range(wasm_base + 128, 64)
                .unwrap()
                .address,
            wasm_base
        );
        // Host address colliding with a Wasm linear-memory page must be refused.
        assert!(values.admit_host_address(wasm_base + 16).is_err());
        // A `calloc` large enough to cross into the Wasm page range must be refused.
        assert!(values.allocate(1, 65536, 2).is_err());
        // Both existing allocations remain cleanly releasable.
        values.release(calloc_base).unwrap();
        values.release(wasm_base).unwrap();
    }
}
