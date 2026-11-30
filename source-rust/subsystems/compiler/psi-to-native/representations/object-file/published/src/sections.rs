//! Section, pool, and symbol-location records assembled by stage 14 for one
//! placed body. All offsets are object-relative; stage 15 rebases them during
//! image composition.

use crate::foreign_calls::{ForeignCallPlacementError, ObjectForeignCall};
use machine_code::PlacedImageAddress;
use machine_code::code_layout::NativeCodeLayout;
use native_object::{
    ObjectPlan, ObjectSymbolHandle, RelocationPlan, SymbolKind, SymbolPlan, SymbolSection,
};
use semantic_vocabulary::MachineId;
use terminal_psi::{TerminalCallableCatalog, TerminalDynamicDispatchCatalog};

pub const BYTE_LITERAL_POOL_SYMBOL_NAME: &str = "omega_byte_literal_pool";
pub const RETAINED_ENTRY_STORAGE_SYMBOL_NAME: &str = "omega_retained_entry_storage";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BodyObjectError {
    Mismatch(&'static str),
    Unsupported(&'static str),
    ForeignCalls(ForeignCallPlacementError),
    NativeCodeLayout(machine_code::code_layout::NativeCodeLayoutError),
    Overflow,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectByteLiteralPool {
    pub symbol: ObjectSymbolHandle,
    pub text_offset: usize,
    pub byte_count: usize,
    pub addresses: Vec<ObjectByteLiteralAddress>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectByteLiteralAddress {
    pub machine: MachineId,
    pub literal: machine_code::ByteLiteralReference,
    pub fields: machine_code::ImageAddressFields,
    pub pool_offset: usize,
    pub byte_count: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObjectFunctionLocation {
    pub machine: MachineId,
    pub symbol: ObjectSymbolHandle,
    pub text_offset: usize,
    pub byte_count: usize,
}

impl AsRef<Self> for ObjectFunctionLocation {
    fn as_ref(&self) -> &Self {
        self
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectCodeDescriptorPool {
    pub catalogs: target_vocabulary::NativeCodeCatalogs,
    pub addresses: Vec<PlacedImageAddress>,
    pub descriptors: Vec<ObjectCodeDescriptor>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectCodeDescriptor {
    pub source: CodeDescriptorSource,
    pub symbol: ObjectSymbolHandle,
    pub data_offset: usize,
    pub byte_count: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CodeDescriptorSource {
    ImplementationTable(u32),
    Machine(semantic_vocabulary::MachineDescriptorId),
}

pub fn code_descriptor_address_source(
    address: &PlacedImageAddress,
) -> Option<CodeDescriptorSource> {
    address
        .implementation_table()
        .map(CodeDescriptorSource::ImplementationTable)
        .or_else(|| {
            address
                .machine_descriptor()
                .map(CodeDescriptorSource::Machine)
        })
}

pub fn code_descriptor_target_entries<'catalog>(
    catalog: &'catalog TerminalDynamicDispatchCatalog,
    callables: &'catalog TerminalCallableCatalog,
    source: CodeDescriptorSource,
) -> Result<impl Iterator<Item = Option<MachineId>> + 'catalog, BodyObjectError> {
    let (rows, single) = match source {
        CodeDescriptorSource::ImplementationTable(table) => {
            let table = catalog
                .table(table)
                .filter(|row| row.id == table)
                .ok_or(BodyObjectError::Mismatch("code descriptor table is absent"))?;
            let interface = catalog
                .interface(table.interface)
                .ok_or(BodyObjectError::Mismatch(
                    "code descriptor table interface is absent",
                ))?;
            if table.rows.len() != interface.slots.len() {
                return Err(BodyObjectError::Mismatch(
                    "code descriptor table call shape changed",
                ));
            }
            (
                Some(table.rows.as_slice()),
                table.rows.is_empty().then_some(None),
            )
        }
        CodeDescriptorSource::Machine(descriptor) => {
            let selected = callables
                .descriptor(descriptor)
                .ok_or(BodyObjectError::Mismatch("machine descriptor is absent"))?;
            if callables.contract(selected.contract).is_none() {
                return Err(BodyObjectError::Mismatch(
                    "machine descriptor has no retained contract",
                ));
            }
            (None, Some(Some(selected.machine)))
        }
    };
    Ok(rows.into_iter().flatten().copied().chain(single))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeCodeLayoutPool {
    pub addresses: Vec<PlacedImageAddress>,
    pub layouts: Vec<NativeLayoutObject>,
    pub data_start: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeLayoutObject {
    pub layout: NativeCodeLayout,
    pub symbol: ObjectSymbolHandle,
    pub data_offset: usize,
    pub byte_count: usize,
}

pub fn declare_image_residence_symbol(
    object: &mut ObjectPlan,
) -> Result<ObjectSymbolHandle, BodyObjectError> {
    if object
        .layout
        .symbols
        .iter()
        .any(|(_, symbol)| symbol.name == RETAINED_ENTRY_STORAGE_SYMBOL_NAME)
    {
        return Err(BodyObjectError::Mismatch(
            "image residence symbol collision",
        ));
    }
    Ok(object.layout.symbols.insert(SymbolPlan {
        name: RETAINED_ENTRY_STORAGE_SYMBOL_NAME.into(),
        section: SymbolSection::None,
        offset: 0,
        size: 0,
        kind: SymbolKind::Object,
    }))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionObjectSections {
    pub object: ObjectPlan,
    pub relocations: RelocationPlan,
    pub text_bytes: Vec<u8>,
    pub data_bytes: Vec<u8>,
    pub functions: Vec<ObjectFunctionLocation>,
    pub foreign_calls: Vec<ObjectForeignCall>,
    pub retained_entry_storage: ObjectSymbolHandle,
    pub byte_literal_pool: Option<ObjectByteLiteralPool>,
    pub code_descriptor_pool: Option<ObjectCodeDescriptorPool>,
    pub native_code_layout_pool: Option<NativeCodeLayoutPool>,
}
