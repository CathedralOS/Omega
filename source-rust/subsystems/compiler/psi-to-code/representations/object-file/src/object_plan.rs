// Arena-backed object plans, relocation records, symbol/import side tables, and binding-consistency checks for image builders.

use arena::{Arena, Handle};
use function_identity::MachineFunctionIdentity;
use target::NativeTarget;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectFileLayout {
    pub sections: Arena<SectionPlan>,
    pub symbols: Arena<SymbolPlan>,
    pub function_symbols: Arena<FunctionSymbolPlan>,
    pub normalized_imports: Vec<NormalizedImportPlan>,
    pub entry_symbol: ObjectSymbolHandle, // Invalid handle until an entry symbol is attached.
    /// The frame each compiled function establishes, for container unwind records.
    pub function_unwinds: Vec<FunctionUnwindPlan>,
}

/// One defined function symbol and the frame its prologue and epilogues establish.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionUnwindPlan {
    pub symbol: ObjectSymbolHandle,
    pub frame: calling_conventions::frame_unwind::FunctionFrameUnwind,
}

impl ObjectFileLayout {
    pub fn with_roots(
        sections: Arena<SectionPlan>,
        symbols: Arena<SymbolPlan>,
        function_symbols: Arena<FunctionSymbolPlan>,
        normalized_imports: Vec<NormalizedImportPlan>,
        entry_symbol: ObjectSymbolHandle,
    ) -> Self {
        Self {
            sections,
            symbols,
            function_symbols,
            normalized_imports,
            entry_symbol,
            function_unwinds: Vec::new(),
        }
    }

    pub fn insert_import(
        &mut self,
        name: impl Into<std::sync::Arc<str>>,
        locator: &target::NormalizedForeignLocator,
    ) -> ObjectSymbolHandle {
        self.insert_normalized_import(name, target::NormalizedImportLocatorRef::Foreign(locator))
    }

    pub fn insert_normalized_import(
        &mut self,
        name: impl Into<std::sync::Arc<str>>,
        locator: target::NormalizedImportLocatorRef<'_>,
    ) -> ObjectSymbolHandle {
        let symbol = self.symbols.insert(SymbolPlan {
            name: name.into(),
            section: SymbolSection::None,
            offset: 0,
            size: 0,
            kind: SymbolKind::Import,
        });
        self.normalized_imports.push(NormalizedImportPlan {
            symbol,
            locator: locator.to_owned(),
        });
        symbol
    }

    pub fn with_capacity(section_capacity: usize, symbol_capacity: usize) -> Self {
        Self::with_roots(
            Arena::with_capacity(section_capacity),
            Arena::with_capacity(symbol_capacity),
            Arena::new(),
            Vec::new(),
            ObjectSymbolHandle::invalid(),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectPlan {
    pub target: NativeTarget,
    pub layout: ObjectFileLayout,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImportRelocationError {
    Mismatch(&'static str),
    Overflow,
}

pub struct PlacedImportCall<'a> {
    pub field: &'a machine_code::PlacedNormalizedForeignCallResolution,
    pub caller_symbol: ObjectSymbolHandle,
    pub locator: target::NormalizedImportLocatorRef<'a>,
    pub callbacks: &'a [machine_code::CallbackAddressMaterialization],
}

impl ObjectPlan {
    /// Each encoded import needs exactly one object symbol. A callback or
    /// private address must still name the function selected before encoding.
    pub fn check_bindings(
        &self,
        bindings: &machine_code::import_code::EncodedBodyBindings,
    ) -> Result<(), &'static str> {
        let layout = &self.layout;
        let imports = &bindings.imports.imports;
        let mismatch = "encoded import bodies differ from the object's import symbols";
        if imports.len() != layout.normalized_imports.len() {
            return Err(mismatch);
        }
        match imports.len() {
            0 => {}
            1 => {
                if imports[0].identity != layout.normalized_imports[0].locator {
                    return Err(mismatch);
                }
            }
            _ => {
                // Fast path: when both sides are already in identical, strictly
                // increasing digest order we verify uniqueness and equality in one
                // pass without allocating temporary sort buffers.
                let mut aligned_and_strictly_increasing = true;
                let mut previous_digest = None;
                for (entry, symbol) in imports.iter().zip(&layout.normalized_imports) {
                    if entry.identity != symbol.locator {
                        aligned_and_strictly_increasing = false;
                        break;
                    }
                    let digest = entry.identity.identity_digest();
                    if previous_digest.is_some_and(|previous| previous >= digest) {
                        aligned_and_strictly_increasing = false;
                        break;
                    }
                    previous_digest = Some(digest);
                }
                if !aligned_and_strictly_increasing {
                    let mut encoded: Vec<_> = imports
                        .iter()
                        .map(|entry| (entry.identity.identity_digest(), &entry.identity))
                        .collect();
                    let mut encoded_unsorted = false;
                    for pair in encoded.windows(2) {
                        match pair[0].0.cmp(&pair[1].0) {
                            std::cmp::Ordering::Less => {}
                            std::cmp::Ordering::Equal => return Err(mismatch),
                            std::cmp::Ordering::Greater => {
                                encoded_unsorted = true;
                                break;
                            }
                        }
                    }
                    if encoded_unsorted {
                        encoded.sort_unstable_by_key(|(digest, _)| *digest);
                        if encoded.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                            return Err(mismatch);
                        }
                    }
                    let mut symbols: Vec<_> = layout
                        .normalized_imports
                        .iter()
                        .map(|symbol| (symbol.locator.identity_digest(), &symbol.locator))
                        .collect();
                    if !symbols.is_sorted_by_key(|(digest, _)| *digest) {
                        symbols.sort_unstable_by_key(|(digest, _)| *digest);
                    }
                    if encoded != symbols {
                        return Err(mismatch);
                    }
                }
            }
        }
        let expected_refs = bindings.private_references.as_ref();
        if layout.function_symbols.len() != expected_refs.len() {
            return Err(
                "object publication changed the closed physical program's private references",
            );
        }
        if !layout
            .function_symbols
            .iter()
            .map(|(_, reference)| reference.identity)
            .eq(expected_refs.iter().copied())
        {
            let mut previous_bytes = None;
            let mut already_sorted = true;
            for (_, reference) in layout.function_symbols.iter() {
                let bytes = reference.identity.to_bytes();
                if previous_bytes.is_some_and(|previous| previous > bytes) {
                    already_sorted = false;
                    break;
                }
                previous_bytes = Some(bytes);
            }
            if already_sorted {
                return Err(
                    "object publication changed the closed physical program's private references",
                );
            }
            let mut references: Vec<_> = layout
                .function_symbols
                .iter()
                .map(|(_, reference)| reference.identity)
                .collect();
            references.sort_unstable_by_key(|identity| identity.to_bytes());
            if references.as_slice() != expected_refs {
                return Err(
                    "object publication changed the closed physical program's private references",
                );
            }
        }
        Ok(())
    }

    pub fn with_import_relocations(
        mut self,
        calls: &[PlacedImportCall<'_>],
    ) -> Result<(Self, RelocationPlan), ImportRelocationError> {
        if calls.is_empty() {
            let target = self.target;
            return Ok((self, RelocationPlan::with_target(target)));
        }
        let callback_count = calls
            .iter()
            .flat_map(|call| call.callbacks)
            .map(|callback| match callback.encoding {
                machine_code::CallbackAddressEncoding::X86_64Relative32 { .. } => 1,
                machine_code::CallbackAddressEncoding::Aarch64PageAddress { .. } => 2,
            })
            .sum::<usize>();
        let mut relocations =
            RelocationPlan::with_record_capacity(self.target, calls.len() + callback_count);
        let mut indexes = ImportRelocationIndexes::default();
        for call in calls {
            self.record_import_call(&mut relocations, &mut indexes, call)?;
        }
        Ok((self, relocations))
    }

    /// An imported call and its callback arguments share one invocation site.
    /// Resolve their symbols and record all instruction fields together.
    fn record_import_call(
        &mut self,
        relocations: &mut RelocationPlan,
        indexes: &mut ImportRelocationIndexes,
        call: &PlacedImportCall<'_>,
    ) -> Result<(), ImportRelocationError> {
        use machine_code::CallbackAddressEncoding;
        let PlacedImportCall {
            field,
            caller_symbol,
            locator,
            callbacks,
        } = *call;
        let caller_text_offset = self
            .layout
            .symbols
            .try_get(caller_symbol)
            .filter(|symbol| {
                symbol.kind == SymbolKind::Function
                    && symbol.section == SymbolSection::Section(SectionKind::Text)
            })
            .ok_or(ImportRelocationError::Mismatch(
                "fragment import caller is absent",
            ))?
            .offset;
        let origin = invocation_relocation_origin(caller_symbol, field.invocation_site);
        for callback in callbacks {
            let Some(callback_symbol) =
                indexes.resolve_callback_function(self, callback.target.callback_function)
            else {
                return Err(ImportRelocationError::Mismatch(
                    "fragment import lacks callback private function",
                ));
            };
            let mut push_callback_relocation = |relocation_offset: usize,
                                                kind: RelocationKind|
             -> Result<(), ImportRelocationError> {
                let offset = caller_text_offset
                    .checked_add(relocation_offset)
                    .ok_or(ImportRelocationError::Overflow)?;
                relocations.push_record(RelocationRecord {
                    origin,
                    section: SectionKind::Text,
                    offset,
                    byte_width: 4,
                    symbol_handle: callback_symbol,
                    addend: 0,
                    kind,
                });
                Ok(())
            };
            match callback.encoding {
                CallbackAddressEncoding::X86_64Relative32 { relocation_offset } => {
                    push_callback_relocation(relocation_offset, RelocationKind::X86_64Relative32)?
                }
                CallbackAddressEncoding::Aarch64PageAddress {
                    page_relocation_offset,
                    page_offset_relocation_offset,
                } => {
                    push_callback_relocation(
                        page_relocation_offset,
                        RelocationKind::Aarch64Page21,
                    )?;
                    push_callback_relocation(
                        page_offset_relocation_offset,
                        RelocationKind::Aarch64PageOffset12,
                    )?;
                }
            }
        }
        let symbol = indexes.resolve_or_insert_import(self, locator)?;
        relocations.push_record(RelocationRecord {
            origin,
            section: SectionKind::Text,
            offset: usize::try_from(field.field_section_offset)
                .map_err(|_| ImportRelocationError::Overflow)?,
            byte_width: usize::from(field.field_byte_width),
            symbol_handle: symbol,
            addend: field.addend,
            kind: RelocationKind::from(field.kind),
        });
        Ok(())
    }

    pub(crate) fn with_layout(target: NativeTarget, layout: ObjectFileLayout) -> Self {
        Self { target, layout }
    }

    pub fn with_capacity(
        target: NativeTarget,
        section_capacity: usize,
        symbol_capacity: usize,
    ) -> Self {
        Self::with_layout(
            target,
            ObjectFileLayout::with_capacity(section_capacity, symbol_capacity),
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectContainerOutput {
    pub bytes: Vec<u8>,
    pub file_name: std::sync::Arc<str>,
    pub format: std::sync::Arc<str>,
    pub text_bytes: usize,
    pub data_bytes: usize,
    pub bss_bytes: usize,
    pub symbols: usize,
    pub relocations: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SectionPlan {
    pub kind: SectionKind,
    pub size: usize,
    pub alignment: usize,
}

impl Default for SectionPlan {
    fn default() -> Self {
        Self {
            kind: SectionKind::Text,
            size: 0,
            alignment: 1,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SectionKind {
    Text,
    Data,
    Bss,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolPlan {
    pub name: std::sync::Arc<str>,
    pub section: SymbolSection,
    pub offset: usize,
    pub size: usize,
    pub kind: SymbolKind,
}

pub type ObjectSymbolHandle = Handle<SymbolPlan>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormalizedImportPlan {
    pub symbol: ObjectSymbolHandle,
    pub locator: target::NormalizedImportLocator,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionSymbolPlan {
    pub identity: MachineFunctionIdentity,
    pub symbol: ObjectSymbolHandle,
}

impl Default for FunctionSymbolPlan {
    fn default() -> Self {
        Self {
            identity: MachineFunctionIdentity::default(),
            symbol: ObjectSymbolHandle::invalid(),
        }
    }
}

impl Default for SymbolPlan {
    fn default() -> Self {
        Self {
            name: "".into(),
            section: SymbolSection::None,
            offset: 0,
            size: 0,
            kind: SymbolKind::Object,
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum SymbolSection {
    #[default]
    None,
    Section(SectionKind),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolKind {
    Function,
    Import,
    Object,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelocationPlan {
    pub target: NativeTarget,
    pub records: Arena<RelocationRecord>,
}

impl Default for RelocationPlan {
    fn default() -> Self {
        Self::with_target(NativeTarget::host())
    }
}

impl RelocationPlan {
    pub fn with_target(target: NativeTarget) -> Self {
        Self::with_record_capacity(target, 0)
    }

    pub fn with_record_capacity(target: NativeTarget, record_capacity: usize) -> Self {
        Self {
            target,
            records: Arena::with_capacity(record_capacity),
        }
    }

    pub fn push_record(&mut self, record: RelocationRecord) -> Handle<RelocationRecord> {
        self.records.insert(record)
    }

    pub fn extend(&mut self, records: impl IntoIterator<Item = RelocationRecord>) {
        for record in records {
            self.records.insert(record);
        }
    }

    pub fn record_count(&self) -> usize {
        self.records.len()
    }

    pub fn records(&self) -> impl Iterator<Item = (Handle<RelocationRecord>, &RelocationRecord)> {
        self.records.iter()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelocationRecord {
    pub origin: RelocationOrigin,
    pub section: SectionKind,
    pub offset: usize,
    pub byte_width: usize,
    pub symbol_handle: ObjectSymbolHandle,
    pub addend: i64,
    pub kind: RelocationKind,
}

impl Default for RelocationRecord {
    fn default() -> Self {
        Self {
            origin: RelocationOrigin::Instruction {
                function_symbol_handle: Handle::invalid(),
                selected_instruction_index: 0,
            },
            section: SectionKind::Text,
            offset: 0,
            byte_width: 0,
            symbol_handle: Handle::invalid(),
            addend: 0,
            kind: RelocationKind::Aarch64Branch26,
        }
    }
}

// Keep operation and edge origins as separate variants so raw u64 ID collisions
// between operation and edge namespaces never conflate relocation origins.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocationOrigin {
    Instruction {
        function_symbol_handle: ObjectSymbolHandle,
        selected_instruction_index: u32,
    },
    SemanticOperation {
        function_symbol_handle: ObjectSymbolHandle,
        operation_identity: u64,
    },
    SemanticEdge {
        function_symbol_handle: ObjectSymbolHandle,
        edge_identity: u64,
    },
    Materialization {
        object_symbol_handle: ObjectSymbolHandle,
    },
}

impl RelocationOrigin {
    pub const fn symbol_handle(self) -> ObjectSymbolHandle {
        match self {
            Self::Instruction {
                function_symbol_handle,
                ..
            } => function_symbol_handle,
            Self::SemanticOperation {
                function_symbol_handle,
                ..
            } => function_symbol_handle,
            Self::SemanticEdge {
                function_symbol_handle,
                ..
            } => function_symbol_handle,
            Self::Materialization {
                object_symbol_handle,
            } => object_symbol_handle,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RelocationKind {
    Aarch64Page21,
    Aarch64PageOffset12,
    Aarch64Branch26,
    Absolute64,
    X86_64Relative32,
}

impl From<machine_code::SelectedFormNormalizedForeignCallFixupKind> for RelocationKind {
    fn from(kind: machine_code::SelectedFormNormalizedForeignCallFixupKind) -> Self {
        use machine_code::SelectedFormNormalizedForeignCallFixupKind;
        match kind {
            SelectedFormNormalizedForeignCallFixupKind::X86Relative32FromNextInstructionToNormalizedForeignImportV1 => RelocationKind::X86_64Relative32,
            SelectedFormNormalizedForeignCallFixupKind::Aarch64BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1 => RelocationKind::Aarch64Branch26,
        }
    }
}

pub fn invocation_relocation_origin(
    symbol: ObjectSymbolHandle,
    site: semantic_vocabulary::InvocationSite,
) -> RelocationOrigin {
    match site {
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            RelocationOrigin::SemanticOperation {
                function_symbol_handle: symbol,
                operation_identity: operation.get(),
            }
        }
        semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
        | semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
        | semantic_vocabulary::InvocationSite::Cleanup { edge, .. } => {
            RelocationOrigin::SemanticEdge {
                function_symbol_handle: symbol,
                edge_identity: edge.get(),
            }
        }
    }
}

pub const fn relocation_kind_tag(kind: RelocationKind) -> u8 {
    match kind {
        RelocationKind::Aarch64Page21 => 1,
        RelocationKind::Aarch64PageOffset12 => 2,
        RelocationKind::Aarch64Branch26 => 3,
        RelocationKind::Absolute64 => 4,
        RelocationKind::X86_64Relative32 => 5,
    }
}

#[derive(Default)]
struct ImportRelocationIndexes {
    imports_by_digest: Option<FlatImportDigestIndex>,
    symbols_by_name: Option<FlatSymbolNameIndex>,
    callbacks_by_identity: Option<Vec<(MachineFunctionIdentity, ObjectSymbolHandle)>>,
}

// Open-addressed linear-probing FNV-1a table over `object.layout.normalized_imports`
// ordinals (`usize::MAX` marks an empty slot), kept at <= 50% load factor.
struct FlatImportDigestIndex {
    buckets: Vec<usize>,
    entry_count: usize,
}

impl FlatImportDigestIndex {
    fn from_object(object: &ObjectPlan) -> Self {
        let count = object.layout.normalized_imports.len();
        let bucket_count = (count.saturating_mul(2)).max(16).next_power_of_two();
        let mut index = Self {
            buckets: vec![usize::MAX; bucket_count],
            entry_count: 0,
        };
        for (ordinal, import) in object.layout.normalized_imports.iter().enumerate() {
            index.insert_without_grow(import.locator.identity_digest(), ordinal);
        }
        index
    }

    fn hash_digest(digest: target::ImportLocatorIdentityDigest) -> usize {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for byte in digest.as_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        (hash ^ (hash >> 32)) as usize
    }

    fn insert_without_grow(&mut self, digest: target::ImportLocatorIdentityDigest, ordinal: usize) {
        let mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_digest(digest) & mask;
        while self.buckets[bucket_index] != usize::MAX {
            bucket_index = (bucket_index + 1) & mask;
        }
        self.buckets[bucket_index] = ordinal;
        self.entry_count += 1;
    }

    fn grow_if_needed(&mut self, object: &ObjectPlan) {
        if (self.entry_count + 1) * 2 <= self.buckets.len() {
            return;
        }
        let new_bucket_count = (self.buckets.len().saturating_mul(2)).max(16);
        self.buckets.clear();
        self.buckets.resize(new_bucket_count, usize::MAX);
        self.entry_count = 0;
        for (ordinal, import) in object.layout.normalized_imports.iter().enumerate() {
            self.insert_without_grow(import.locator.identity_digest(), ordinal);
        }
    }

    fn find(
        &self,
        object: &ObjectPlan,
        digest: target::ImportLocatorIdentityDigest,
        locator: target::NormalizedImportLocatorRef<'_>,
    ) -> Option<ObjectSymbolHandle> {
        let mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_digest(digest) & mask;
        loop {
            let ordinal = self.buckets[bucket_index];
            if ordinal == usize::MAX {
                return None;
            }
            let import = &object.layout.normalized_imports[ordinal];
            if import.locator.identity_digest() == digest && import.locator.as_ref() == locator {
                return Some(import.symbol);
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn insert(
        &mut self,
        object: &ObjectPlan,
        digest: target::ImportLocatorIdentityDigest,
        ordinal: usize,
    ) {
        self.grow_if_needed(object);
        self.insert_without_grow(digest, ordinal);
    }
}

// Open-addressed linear-probing table over symbol names so import insertion
// detects name collisions in O(1) average time instead of scanning the arena.
struct FlatSymbolNameIndex {
    buckets: Vec<Option<ObjectSymbolHandle>>,
    entry_count: usize,
}

impl FlatSymbolNameIndex {
    fn from_object(object: &ObjectPlan) -> Self {
        let count = object.layout.symbols.len();
        let bucket_count = (count.saturating_mul(2)).max(16).next_power_of_two();
        let mut index = Self {
            buckets: vec![None; bucket_count],
            entry_count: 0,
        };
        for (handle, symbol) in object.layout.symbols.iter() {
            index.insert_without_grow(&symbol.name, handle);
        }
        index
    }

    fn hash_name(name: &str) -> usize {
        let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
        for &byte in name.as_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        (hash ^ (hash >> 32)) as usize
    }

    fn insert_without_grow(&mut self, name: &str, handle: ObjectSymbolHandle) {
        let mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_name(name) & mask;
        while self.buckets[bucket_index].is_some() {
            bucket_index = (bucket_index + 1) & mask;
        }
        self.buckets[bucket_index] = Some(handle);
        self.entry_count += 1;
    }

    fn grow_if_needed(&mut self, object: &ObjectPlan) {
        if (self.entry_count + 1) * 2 <= self.buckets.len() {
            return;
        }
        let new_bucket_count = (self.buckets.len().saturating_mul(2)).max(16);
        self.buckets.clear();
        self.buckets.resize(new_bucket_count, None);
        self.entry_count = 0;
        for (handle, symbol) in object.layout.symbols.iter() {
            self.insert_without_grow(&symbol.name, handle);
        }
    }

    fn contains_name(&self, object: &ObjectPlan, name: &str) -> bool {
        let mask = self.buckets.len() - 1;
        let mut bucket_index = Self::hash_name(name) & mask;
        loop {
            let Some(handle) = self.buckets[bucket_index] else {
                return false;
            };
            if object.layout.symbols.get(handle).name.as_ref() == name {
                return true;
            }
            bucket_index = (bucket_index + 1) & mask;
        }
    }

    fn insert(&mut self, object: &ObjectPlan, name: &str, handle: ObjectSymbolHandle) {
        self.grow_if_needed(object);
        self.insert_without_grow(name, handle);
    }
}

impl ImportRelocationIndexes {
    fn resolve_callback_function(
        &mut self,
        object: &ObjectPlan,
        identity: MachineFunctionIdentity,
    ) -> Option<ObjectSymbolHandle> {
        if !identity.is_valid() {
            return None;
        }
        if object.layout.function_symbols.len() <= 8 {
            return crate::object_function_reference(object, identity).map(|(handle, _)| handle);
        }
        let index = self.callbacks_by_identity.get_or_insert_with(|| {
            let mut entries: Vec<(MachineFunctionIdentity, ObjectSymbolHandle)> = object
                .layout
                .function_symbols
                .iter()
                .map(|(_, binding)| (binding.identity, binding.symbol))
                .collect();
            if !entries.is_sorted_by_key(|(id, _)| id.to_bytes()) {
                entries.sort_unstable_by_key(|(id, _)| id.to_bytes());
            }
            entries
        });
        let key = identity.to_bytes();
        let entry_position = index.partition_point(|(candidate, _)| candidate.to_bytes() < key);
        let (matched, symbol_handle) = *index.get(entry_position)?;
        if matched != identity
            || index
                .get(entry_position + 1)
                .is_some_and(|(next, _)| *next == identity)
        {
            return None;
        }
        let symbol = object.layout.symbols.try_get(symbol_handle)?;
        (symbol.kind == SymbolKind::Function).then_some(symbol_handle)
    }

    fn resolve_or_insert_import(
        &mut self,
        object: &mut ObjectPlan,
        locator: target::NormalizedImportLocatorRef<'_>,
    ) -> Result<ObjectSymbolHandle, ImportRelocationError> {
        let digest = locator.identity_digest();
        let import_index = self
            .imports_by_digest
            .get_or_insert_with(|| FlatImportDigestIndex::from_object(object));
        if let Some(symbol) = import_index.find(object, digest, locator) {
            return Ok(symbol);
        }
        let name = crate::normalized_import_symbol_name(locator);
        let symbols_by_name = self
            .symbols_by_name
            .get_or_insert_with(|| FlatSymbolNameIndex::from_object(object));
        if symbols_by_name.contains_name(object, &name) {
            return Err(ImportRelocationError::Mismatch(
                "fragment import symbol name collision",
            ));
        }
        let new_ordinal = object.layout.normalized_imports.len();
        let symbol = object.layout.insert_normalized_import(name, locator);
        let inserted_name = object.layout.symbols.get(symbol).name.as_ref();
        symbols_by_name.insert(object, inserted_name, symbol);
        import_index.insert(object, digest, new_ordinal);
        Ok(symbol)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        FunctionSymbolPlan, ImportRelocationError, ImportRelocationIndexes, ObjectPlan,
        RelocationOrigin, SectionKind, SymbolKind, SymbolPlan, SymbolSection,
    };
    use arena::Handle;
    use function_identity::MachineFunctionIdentity;
    use target::{
        ForeignLocatorCandidate, NativeTarget, NormalizedImportLocatorRef, TargetProfile,
        normalize_foreign_locator,
    };
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

    #[test]
    fn semantic_operation_and_edge_origins_keep_disjoint_identities() {
        let function_symbol_handle = Handle::invalid();
        let operation = RelocationOrigin::SemanticOperation {
            function_symbol_handle,
            operation_identity: 7,
        };
        let edge = RelocationOrigin::SemanticEdge {
            function_symbol_handle,
            edge_identity: 7,
        };

        assert_eq!(operation.symbol_handle(), function_symbol_handle);
        assert_eq!(edge.symbol_handle(), function_symbol_handle);
        assert_ne!(operation, edge);
    }

    #[test]
    fn with_import_relocations_fast_paths_empty_calls() {
        let object = ObjectPlan::with_capacity(NativeTarget::host(), 1, 1);
        let (returned, relocations) = object
            .with_import_relocations(&[])
            .expect("empty calls succeed");
        assert_eq!(relocations.record_count(), 0);
        assert!(returned.layout.normalized_imports.is_empty());
    }

    #[test]
    fn indexed_import_resolution_dedups_and_rejects_name_collisions() {
        let mut object = ObjectPlan::with_capacity(NativeTarget::windows_x64(), 1, 16);
        let mut indexes = ImportRelocationIndexes::default();
        let loc_a = normalize_foreign_locator(
            ForeignLocatorCandidate::PeByName {
                library: b"kernel32.dll".to_vec(),
                export: b"sym_a".to_vec(),
            },
            TargetProfile::WindowsX64,
        )
        .expect("valid loc_a");
        let loc_b = normalize_foreign_locator(
            ForeignLocatorCandidate::PeByName {
                library: b"kernel32.dll".to_vec(),
                export: b"sym_b".to_vec(),
            },
            TargetProfile::WindowsX64,
        )
        .expect("valid loc_b");
        let loc_c = normalize_foreign_locator(
            ForeignLocatorCandidate::PeByName {
                library: b"kernel32.dll".to_vec(),
                export: b"sym_c".to_vec(),
            },
            TargetProfile::WindowsX64,
        )
        .expect("valid loc_c");

        let sym_a1 = indexes
            .resolve_or_insert_import(&mut object, NormalizedImportLocatorRef::Foreign(&loc_a))
            .expect("insert a");
        let sym_a2 = indexes
            .resolve_or_insert_import(&mut object, NormalizedImportLocatorRef::Foreign(&loc_a))
            .expect("reuse a");
        assert_eq!(sym_a1, sym_a2);

        let sym_b = indexes
            .resolve_or_insert_import(&mut object, NormalizedImportLocatorRef::Foreign(&loc_b))
            .expect("insert b");
        assert_ne!(sym_a1, sym_b);
        assert_eq!(object.layout.normalized_imports.len(), 2);

        // Pre-seed a colliding symbol name for a distinct import locator.
        let loc_c_ref = NormalizedImportLocatorRef::Foreign(&loc_c);
        let colliding_name = crate::normalized_import_symbol_name(loc_c_ref);
        object.layout.symbols.insert(SymbolPlan {
            name: colliding_name.into(),
            section: SymbolSection::Section(SectionKind::Text),
            offset: 0,
            size: 0,
            kind: SymbolKind::Function,
        });
        let mut fresh_indexes = ImportRelocationIndexes::default();
        assert_eq!(
            fresh_indexes.resolve_or_insert_import(&mut object, loc_c_ref),
            Err(ImportRelocationError::Mismatch(
                "fragment import symbol name collision",
            ))
        );
    }

    #[test]
    fn indexed_callback_resolution_enforces_uniqueness_over_many_functions() {
        let mut object = ObjectPlan::with_capacity(NativeTarget::host(), 1, 16);
        let caller = TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([7; 32]),
        };
        let mut target_id = MachineFunctionIdentity::default();
        let mut target_handle = Handle::invalid();
        let dup_id = MachineFunctionIdentity::callback_thunk(caller, 99).expect("valid dup id");
        for thunk_index in 0usize..12 {
            let identity = if thunk_index >= 10 {
                dup_id
            } else {
                MachineFunctionIdentity::callback_thunk(caller, thunk_index + 1).expect("valid id")
            };
            let handle = object.layout.symbols.insert(SymbolPlan {
                name: format!("fn_{thunk_index}").into(),
                section: SymbolSection::Section(SectionKind::Text),
                offset: thunk_index * 16,
                size: 16,
                kind: SymbolKind::Function,
            });
            object.layout.function_symbols.insert(FunctionSymbolPlan {
                identity,
                symbol: handle,
            });
            if thunk_index == 5 {
                target_id = identity;
                target_handle = handle;
            }
        }
        let mut indexes = ImportRelocationIndexes::default();
        assert_eq!(
            indexes.resolve_callback_function(&object, target_id),
            Some(target_handle)
        );
        assert_eq!(indexes.resolve_callback_function(&object, dup_id), None);
    }
}
