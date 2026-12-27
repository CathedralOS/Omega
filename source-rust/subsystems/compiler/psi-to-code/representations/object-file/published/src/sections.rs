// Object-relative section, pool, and symbol-location records assembled for a placed body before stage 15 rebasing.

use crate::foreign_calls::{ForeignCallPlacementError, ObjectForeignCall};
use machine_code::PlacedImageAddress;
use machine_code::code_layout::NativeCodeLayout;
use native_object::{
    ObjectPlan, ObjectSymbolHandle, RelocationPlan, SymbolKind, SymbolPlan, SymbolSection,
};
use semantic_vocabulary::MachineId;
use terminal_psi::TerminalCallableCatalog;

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
    Machine(semantic_vocabulary::MachineDescriptorId),
}

pub fn code_descriptor_address_source(
    address: &PlacedImageAddress,
) -> Option<CodeDescriptorSource> {
    address
        .machine_descriptor()
        .map(CodeDescriptorSource::Machine)
}

pub fn code_descriptor_target_entries<'catalog>(
    callables: &'catalog TerminalCallableCatalog,
    source: CodeDescriptorSource,
) -> Result<impl Iterator<Item = Option<MachineId>> + 'catalog, BodyObjectError> {
    let single = match source {
        CodeDescriptorSource::Machine(descriptor) => {
            let selected = callables
                .descriptor(descriptor)
                .ok_or(BodyObjectError::Mismatch("machine descriptor is absent"))?;
            if callables.contract(selected.contract).is_none() {
                return Err(BodyObjectError::Mismatch(
                    "machine descriptor has no retained contract",
                ));
            }
            Some(selected.machine)
        }
    };
    Ok(std::iter::once(single))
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
        .any(|(_, symbol)| symbol.name.as_ref() == RETAINED_ENTRY_STORAGE_SYMBOL_NAME)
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

#[derive(Debug, Clone, Eq)]
pub struct FunctionObjectSections {
    pub object: std::sync::Arc<ObjectPlan>,
    pub relocations: std::sync::Arc<RelocationPlan>,
    pub text_bytes: std::sync::Arc<Vec<u8>>, // Object-relative executable code bytes; rebased by stage 15.
    pub data_bytes: std::sync::Arc<Vec<u8>>, // Object-relative read-only/data bytes (descriptors, layouts); rebased by stage 15.
    pub functions: std::sync::Arc<[ObjectFunctionLocation]>,
    pub foreign_calls: std::sync::Arc<[ObjectForeignCall]>,
    pub retained_entry_storage: ObjectSymbolHandle, // Undefined image-residence symbol resolved during image composition.
    pub byte_literal_pool: Option<std::sync::Arc<ObjectByteLiteralPool>>,
    pub code_descriptor_pool: Option<std::sync::Arc<ObjectCodeDescriptorPool>>,
    pub native_code_layout_pool: Option<std::sync::Arc<NativeCodeLayoutPool>>,
}

fn arc_eq<T: ?Sized + PartialEq>(left: &std::sync::Arc<T>, right: &std::sync::Arc<T>) -> bool {
    std::sync::Arc::ptr_eq(left, right) || **left == **right
}

fn opt_arc_eq<T: PartialEq>(
    left: &Option<std::sync::Arc<T>>,
    right: &Option<std::sync::Arc<T>>,
) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => arc_eq(left, right),
        (None, None) => true,
        _ => false,
    }
}

impl PartialEq for FunctionObjectSections {
    fn eq(&self, other: &Self) -> bool {
        self.retained_entry_storage == other.retained_entry_storage
            && arc_eq(&self.object, &other.object)
            && arc_eq(&self.relocations, &other.relocations)
            && arc_eq(&self.text_bytes, &other.text_bytes)
            && arc_eq(&self.data_bytes, &other.data_bytes)
            && arc_eq(&self.functions, &other.functions)
            && arc_eq(&self.foreign_calls, &other.foreign_calls)
            && opt_arc_eq(&self.byte_literal_pool, &other.byte_literal_pool)
            && opt_arc_eq(&self.code_descriptor_pool, &other.code_descriptor_pool)
            && opt_arc_eq(
                &self.native_code_layout_pool,
                &other.native_code_layout_pool,
            )
    }
}
