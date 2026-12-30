// Support module for `object`: links compiler-private callback function objects
// into a root `ObjectArtifact`, remapping local symbols/relocations/unwinds
// without namespace collisions and replaying composition on validation.

use std::sync::Arc;

use crate::{
    FunctionFragmentObjectArtifactError as Error, ObjectArtifact, ObjectCompilerPrivateFunction,
    PrivateFunctionObject, PrivateObjectSymbolBinding,
};
use function_identity::MachineFunctionIdentity;
use native_object::{
    FunctionSymbolPlan, ObjectPlan, ObjectSymbolHandle, RelocationOrigin, SectionKind, SectionPlan,
    SymbolKind, SymbolPlan, SymbolSection,
};

// Small-size threshold before inline linear scans spill to open-addressed hash
// tables. Most composed objects carry only a handful of private bodies or imports.
const INLINE_COMPOSITION_INDEX_LIMIT: usize = 16;

// 64-bit FNV-1a hash used by the internal open-addressed composition tables.
#[inline]
fn hash_bytes(bytes: &[u8]) -> usize {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    hash as usize
}

#[inline]
fn hash_identity(identity: MachineFunctionIdentity) -> usize {
    hash_bytes(&identity.to_bytes())
}

enum SmallIdentityMap<V: Copy> {
    Inline {
        entries: Vec<(MachineFunctionIdentity, V)>,
    },
    Spilled {
        slots: Vec<Option<(MachineFunctionIdentity, V)>>,
        occupied_count: usize,
    },
}

impl<V: Copy> SmallIdentityMap<V> {
    fn new() -> Self {
        Self::Inline {
            entries: Vec::new(),
        }
    }

    fn get(&self, key: MachineFunctionIdentity) -> Option<V> {
        match self {
            Self::Inline { entries } => entries
                .iter()
                .find_map(|&(existing, value)| (existing == key).then_some(value)),
            Self::Spilled { slots, .. } => {
                let mask = slots.len() - 1;
                let mut slot_index = hash_identity(key) & mask;
                loop {
                    match slots[slot_index] {
                        None => return None,
                        Some((existing, value)) if existing == key => return Some(value),
                        Some(_) => slot_index = (slot_index + 1) & mask,
                    }
                }
            }
        }
    }

    fn contains(&self, key: MachineFunctionIdentity) -> bool {
        self.get(key).is_some()
    }

    fn insert_if_absent(&mut self, key: MachineFunctionIdentity, value: V) -> bool {
        match self {
            Self::Inline { entries } => {
                if entries.iter().any(|&(existing, _)| existing == key) {
                    return false;
                }
                if entries.len() < INLINE_COMPOSITION_INDEX_LIMIT {
                    entries.push((key, value));
                    return true;
                }
                let mut slots = vec![None; 64];
                for &(existing, existing_value) in entries.iter() {
                    insert_identity_slot(&mut slots, existing, existing_value);
                }
                let inserted = insert_identity_slot(&mut slots, key, value);
                let occupied_count = entries.len() + usize::from(inserted);
                *self = Self::Spilled {
                    slots,
                    occupied_count,
                };
                inserted
            }
            Self::Spilled {
                slots,
                occupied_count,
            } => {
                // Grow at 70% load (`(n + 1) * 10 >= cap * 7` avoids integer division).
                if (*occupied_count + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2];
                    for (existing, existing_value) in slots.iter().copied().flatten() {
                        insert_identity_slot(&mut grown, existing, existing_value);
                    }
                    *slots = grown;
                }
                if insert_identity_slot(slots, key, value) {
                    *occupied_count += 1;
                    true
                } else {
                    false
                }
            }
        }
    }
}

fn insert_identity_slot<V: Copy>(
    slots: &mut [Option<(MachineFunctionIdentity, V)>],
    key: MachineFunctionIdentity,
    value: V,
) -> bool {
    let mask = slots.len() - 1;
    let mut slot_index = hash_identity(key) & mask;
    loop {
        match slots[slot_index] {
            None => {
                slots[slot_index] = Some((key, value));
                return true;
            }
            Some((existing, _)) if existing == key => return false,
            Some(_) => slot_index = (slot_index + 1) & mask,
        }
    }
}

const EMPTY_IMPORT_SLOT: u32 = u32::MAX;

struct NormalizedImportIndex {
    slots: Option<Vec<u32>>,
}

impl NormalizedImportIndex {
    fn new() -> Self {
        Self { slots: None }
    }

    fn locator_hash(locator: &target::NormalizedImportLocator) -> usize {
        let digest = locator.as_ref().identity_digest();
        hash_bytes(&digest.as_bytes())
    }

    fn rebuild(&mut self, imports: &[native_object::NormalizedImportPlan]) {
        let slot_count = (imports.len().saturating_mul(2))
            .next_power_of_two()
            .max(64);
        let mask = slot_count - 1;
        let mut slots = vec![EMPTY_IMPORT_SLOT; slot_count];
        for (import_index, import) in imports.iter().enumerate() {
            let import_slot =
                u32::try_from(import_index).expect("normalized import index fits u32");
            assert!(
                import_slot != EMPTY_IMPORT_SLOT,
                "normalized import index collides with empty slot sentinel"
            );
            let mut slot_index = Self::locator_hash(&import.locator) & mask;
            while slots[slot_index] != EMPTY_IMPORT_SLOT {
                slot_index = (slot_index + 1) & mask;
            }
            slots[slot_index] = import_slot;
        }
        self.slots = Some(slots);
    }

    fn find(
        &mut self,
        imports: &[native_object::NormalizedImportPlan],
        locator: &target::NormalizedImportLocator,
    ) -> Option<ObjectSymbolHandle> {
        if imports.len() <= INLINE_COMPOSITION_INDEX_LIMIT && self.slots.is_none() {
            return imports
                .iter()
                .find(|import| import.locator == *locator)
                .map(|import| import.symbol);
        }
        if self.slots.is_none() {
            self.rebuild(imports);
        }
        let slots = self.slots.as_deref().expect("normalized import slots");
        let mask = slots.len() - 1;
        let mut slot_index = Self::locator_hash(locator) & mask;
        loop {
            let entry_slot = slots[slot_index];
            if entry_slot == EMPTY_IMPORT_SLOT {
                return None;
            }
            let import_index = entry_slot as usize;
            if imports[import_index].locator == *locator {
                return Some(imports[import_index].symbol);
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn record_inserted(&mut self, imports: &[native_object::NormalizedImportPlan]) {
        if imports.len() <= INLINE_COMPOSITION_INDEX_LIMIT && self.slots.is_none() {
            return;
        }
        let inserted_index = imports.len() - 1;
        let Some(slots) = self.slots.as_mut() else {
            self.rebuild(imports);
            return;
        };
        // Maintain <= 70% load factor without integer division.
        if imports.len() * 10 >= slots.len() * 7 {
            self.rebuild(imports);
            return;
        }
        let inserted_slot =
            u32::try_from(inserted_index).expect("normalized import index fits u32");
        assert!(
            inserted_slot != EMPTY_IMPORT_SLOT,
            "normalized import index collides with empty slot sentinel"
        );
        let mask = slots.len() - 1;
        let mut slot_index = Self::locator_hash(&imports[inserted_index].locator) & mask;
        while slots[slot_index] != EMPTY_IMPORT_SLOT {
            slot_index = (slot_index + 1) & mask;
        }
        slots[slot_index] = inserted_slot;
    }
}

struct SymbolNameIndex {
    slots: Option<Vec<Option<ObjectSymbolHandle>>>,
    occupied_count: usize,
}

impl SymbolNameIndex {
    fn new() -> Self {
        Self {
            slots: None,
            occupied_count: 0,
        }
    }

    fn rebuild(&mut self, symbols: &arena::Arena<SymbolPlan>) {
        let slot_count = (symbols.len().saturating_mul(2))
            .next_power_of_two()
            .max(64);
        let mask = slot_count - 1;
        let mut slots: Vec<Option<ObjectSymbolHandle>> = vec![None; slot_count];
        let mut occupied_count = 0usize;
        for (handle, symbol) in symbols.iter() {
            let mut slot_index = hash_bytes(symbol.name.as_bytes()) & mask;
            loop {
                match slots[slot_index] {
                    None => {
                        slots[slot_index] = Some(handle);
                        occupied_count += 1;
                        break;
                    }
                    Some(existing) if symbols.get(existing).name == symbol.name => break,
                    Some(_) => slot_index = (slot_index + 1) & mask,
                }
            }
        }
        self.slots = Some(slots);
        self.occupied_count = occupied_count;
    }

    fn contains(&mut self, symbols: &arena::Arena<SymbolPlan>, name: &str) -> bool {
        if symbols.len() <= INLINE_COMPOSITION_INDEX_LIMIT && self.slots.is_none() {
            return symbols
                .iter()
                .any(|(_, symbol)| symbol.name.as_ref() == name);
        }
        if self.slots.is_none() {
            self.rebuild(symbols);
        }
        let slots = self.slots.as_deref().expect("symbol name slots");
        let mask = slots.len() - 1;
        let mut slot_index = hash_bytes(name.as_bytes()) & mask;
        loop {
            match slots[slot_index] {
                None => return false,
                Some(handle) if symbols.get(handle).name.as_ref() == name => return true,
                Some(_) => slot_index = (slot_index + 1) & mask,
            }
        }
    }

    fn record_inserted(&mut self, symbols: &arena::Arena<SymbolPlan>, handle: ObjectSymbolHandle) {
        if symbols.len() <= INLINE_COMPOSITION_INDEX_LIMIT && self.slots.is_none() {
            return;
        }
        let Some(slots) = self.slots.as_mut() else {
            self.rebuild(symbols);
            return;
        };
        // Maintain <= 70% load factor without integer division.
        if (self.occupied_count + 1) * 10 >= slots.len() * 7 {
            self.rebuild(symbols);
            return;
        }
        let name = symbols.get(handle).name.as_ref();
        let mask = slots.len() - 1;
        let mut slot_index = hash_bytes(name.as_bytes()) & mask;
        loop {
            match slots[slot_index] {
                None => {
                    slots[slot_index] = Some(handle);
                    self.occupied_count += 1;
                    return;
                }
                Some(existing) if symbols.get(existing).name.as_ref() == name => return,
                Some(_) => slot_index = (slot_index + 1) & mask,
            }
        }
    }
}

pub fn compose_private_function_objects(
    source: ObjectArtifact,
    private_objects: &[PrivateFunctionObject],
) -> Result<ObjectArtifact, Error> {
    compose_private_function_objects_with_retention(source, private_objects, true)
}

pub fn compose_private_function_objects_with_retention(
    source: ObjectArtifact,
    private_objects: &[PrivateFunctionObject],
    retain_composition_source: bool,
) -> Result<ObjectArtifact, Error> {
    crate::object_artifact::installed_stack::validate_installed_stack_requirements(
        &source,
        private_objects,
    )?;
    if private_objects.is_empty() {
        require_definitions(&source.object)?;
        return Ok(source);
    }
    if source.composition_source.is_some() || !source.private_functions.is_empty() {
        return Err(Error::Mismatch(
            "object composition requires an unlinked root",
        ));
    }
    let mut linked = if retain_composition_source {
        let source = Arc::new(source);
        let mut cloned = source.as_ref().clone();
        cloned.composition_source = Some(source);
        cloned
    } else {
        source
    };
    let mut private_by_identity = SmallIdentityMap::new();
    for (private_index, private) in private_objects.iter().enumerate() {
        private_by_identity.insert_if_absent(private.identity, private_index);
    }
    let mut function_symbols = SmallIdentityMap::new();
    let mut demands = Vec::new();
    let mut seen_demands = SmallIdentityMap::new();
    for (_, reference) in linked.object.layout.function_symbols.iter() {
        function_symbols.insert_if_absent(reference.identity, reference.symbol);
        if seen_demands.insert_if_absent(reference.identity, ()) {
            demands.push(reference.identity);
        }
    }
    let mut next_demand = 0;
    while next_demand < demands.len() {
        let private_index = private_by_identity
            .get(demands[next_demand])
            .ok_or(Error::Mismatch("missing private function definition"))?;
        let private = &private_objects[private_index];
        for (_, reference) in private.body.object.layout.function_symbols.iter() {
            if seen_demands.insert_if_absent(reference.identity, ()) {
                demands.push(reference.identity);
            }
        }
        next_demand += 1;
    }
    let mut symbol_names = SymbolNameIndex::new();
    let mut seen_identities = SmallIdentityMap::new();
    for private in private_objects {
        if !seen_identities.insert_if_absent(private.identity, ())
            || !seen_demands.contains(private.identity)
            || private.identity.callback_thunk_placement_index().is_none()
            || private.body.target != linked.target
            || private.body.profile != linked.profile
            || private.body.hosted_entry.is_some()
            || private.body.physical_entry.is_some()
            || private.body.composition_source.is_some()
            || !private.body.private_functions.is_empty()
        {
            return Err(Error::Mismatch(
                "private body identity, target or entry custody changed",
            ));
        }
        private_symbol(
            Arc::make_mut(&mut linked.object),
            &mut symbol_names,
            &mut function_symbols,
            private.identity,
        )?;
    }
    let mut normalized_import_index = NormalizedImportIndex::new();
    for private in private_objects {
        std::sync::Arc::make_mut(&mut linked.imports)
            .join(&private.body.imports)
            .map_err(Error::Mismatch)?;
        if let Some(code) = &private.body.windows_internet {
            if linked
                .windows_internet
                .as_ref()
                .is_some_and(|root| root != code)
            {
                return Err(Error::Mismatch(
                    "private bodies disagree on Windows helper code",
                ));
            }
            linked.windows_internet = Some(code.clone());
        }
        append_body(
            &mut linked,
            &mut symbol_names,
            &mut function_symbols,
            &mut normalized_import_index,
            private,
        )?;
    }
    require_definitions(&linked.object)?;
    let sections = linked
        .object
        .layout
        .sections
        .iter()
        .map(|(handle, _)| handle)
        .collect::<Vec<_>>();
    let linked_object = Arc::make_mut(&mut linked.object);
    for handle in sections {
        let section = linked_object.layout.sections.get_mut(handle);
        section.size = match section.kind {
            SectionKind::Text => linked.text_bytes.len(),
            SectionKind::Data => linked.data_bytes.len(),
            _ => return Err(Error::Unsupported("private object section kind")),
        };
    }
    Ok(linked)
}

fn private_symbol(
    object: &mut ObjectPlan,
    symbol_names: &mut SymbolNameIndex,
    function_symbols: &mut SmallIdentityMap<ObjectSymbolHandle>,
    identity: MachineFunctionIdentity,
) -> Result<ObjectSymbolHandle, Error> {
    if let Some(symbol) = function_symbols.get(identity) {
        return Ok(symbol);
    }
    let name = native_object::private_function_symbol_name(identity)
        .ok_or(Error::Mismatch("invalid private function identity"))?;
    if symbol_names.contains(&object.layout.symbols, &name) {
        return Err(Error::Mismatch("private function symbol collision"));
    }
    let symbol = object.layout.symbols.insert(SymbolPlan {
        name: name.into(),
        kind: SymbolKind::Function,
        ..SymbolPlan::default()
    });
    symbol_names.record_inserted(&object.layout.symbols, symbol);
    object
        .layout
        .function_symbols
        .insert(FunctionSymbolPlan { identity, symbol });
    function_symbols.insert_if_absent(identity, symbol);
    Ok(symbol)
}

fn append_body(
    linked: &mut ObjectArtifact,
    symbol_names: &mut SymbolNameIndex,
    function_symbols: &mut SmallIdentityMap<ObjectSymbolHandle>,
    normalized_import_index: &mut NormalizedImportIndex,
    private: &PrivateFunctionObject,
) -> Result<(), Error> {
    let body = &private.body;
    let prefix = native_object::private_function_symbol_name(private.identity)
        .ok_or(Error::Mismatch("invalid private identity"))?;
    let text_offset = align_section(linked, symbol_names, SectionKind::Text, &prefix)?;
    let data_offset = align_section(linked, symbol_names, SectionKind::Data, &prefix)?;
    let mut bindings = arena::Arena::with_capacity(body.object.layout.symbols.len());
    let fn_symbols = &body.object.layout.function_symbols;
    let mut fn_by_slot: Vec<Option<(ObjectSymbolHandle, MachineFunctionIdentity)>> =
        if fn_symbols.is_empty() {
            Vec::new()
        } else {
            let max_slot = fn_symbols
                .iter()
                .filter(|(_, row)| row.symbol.is_valid())
                .map(|(_, row)| row.symbol.arena_index() as usize)
                .max();
            match max_slot {
                Some(max_slot) => vec![None; max_slot + 1],
                None => Vec::new(),
            }
        };
    let mut fn_slot_collision = false;
    for (_, row) in fn_symbols.iter() {
        if !row.symbol.is_valid() {
            continue;
        }
        let slot = row.symbol.arena_index() as usize;
        if fn_by_slot[slot].is_none() {
            fn_by_slot[slot] = Some((row.symbol, row.identity));
        } else {
            fn_slot_collision = true;
        }
    }
    let body_imports = &body.object.layout.normalized_imports;
    let mut import_by_slot: Vec<usize> = if body_imports.is_empty() {
        Vec::new()
    } else {
        let max_slot = body_imports
            .iter()
            .filter(|import| import.symbol.is_valid())
            .map(|import| import.symbol.arena_index() as usize)
            .max();
        match max_slot {
            Some(max_slot) => vec![usize::MAX; max_slot + 1],
            None => Vec::new(),
        }
    };
    let mut import_slot_collision = false;
    for (index, import) in body_imports.iter().enumerate() {
        if !import.symbol.is_valid() {
            continue;
        }
        let slot = import.symbol.arena_index() as usize;
        if import_by_slot[slot] == usize::MAX {
            import_by_slot[slot] = index;
        } else {
            import_slot_collision = true;
        }
    }
    for (local, symbol) in body.object.layout.symbols.iter() {
        let local_slot = local.arena_index() as usize;
        let private_reference = match fn_by_slot.get(local_slot).copied().flatten() {
            Some((sym, identity)) if sym == local => Some(identity),
            _ if fn_slot_collision => fn_symbols
                .iter()
                .find(|(_, row)| row.symbol == local)
                .map(|(_, row)| row.identity),
            _ => None,
        };
        let linked_symbol = if local == body.object.layout.entry_symbol
            && private.entry_bridge.is_none()
        {
            let linked_object = Arc::make_mut(&mut linked.object);
            let handle = private_symbol(
                linked_object,
                symbol_names,
                function_symbols,
                private.identity,
            )?;
            let destination = linked_object.layout.symbols.get_mut(handle);
            if destination.section != SymbolSection::None {
                return Err(Error::Mismatch("duplicate private function definition"));
            }
            destination.section = SymbolSection::Section(SectionKind::Text);
            destination.offset = symbol
                .offset
                .checked_add(text_offset)
                .ok_or(Error::Overflow)?;
            destination.size = symbol.size;
            handle
        } else if local == body.retained_entry_storage {
            if !linked.retained_entry_storage.is_valid() {
                let linked_object = Arc::make_mut(&mut linked.object);
                linked.retained_entry_storage =
                    published_object::declare_image_residence_symbol(linked_object)?;
                symbol_names
                    .record_inserted(&linked_object.layout.symbols, linked.retained_entry_storage);
            }
            linked.retained_entry_storage
        } else if let Some(identity) = private_reference {
            private_symbol(
                Arc::make_mut(&mut linked.object),
                symbol_names,
                function_symbols,
                identity,
            )?
        } else if symbol.kind == SymbolKind::Import {
            let direct_import = import_by_slot
                .get(local_slot)
                .copied()
                .filter(|&index| index != usize::MAX)
                .map(|index| &body_imports[index])
                .filter(|import| import.symbol == local);
            let locator = match direct_import {
                Some(import) => Some(import),
                None if import_slot_collision => {
                    body_imports.iter().find(|import| import.symbol == local)
                }
                None => None,
            }
            .ok_or(Error::Mismatch("private import has no normalized locator"))?;
            if let Some(symbol) = normalized_import_index
                .find(&linked.object.layout.normalized_imports, &locator.locator)
            {
                symbol
            } else {
                let name = native_object::normalized_import_symbol_name(locator.locator.as_ref());
                let linked_object = Arc::make_mut(&mut linked.object);
                if symbol_names.contains(&linked_object.layout.symbols, &name) {
                    return Err(Error::Mismatch("private import symbol name collision"));
                }
                let symbol = linked_object
                    .layout
                    .insert_normalized_import(name, locator.locator.as_ref());
                symbol_names.record_inserted(&linked_object.layout.symbols, symbol);
                normalized_import_index.record_inserted(&linked_object.layout.normalized_imports);
                symbol
            }
        } else {
            let mut relocated = symbol.clone();
            relocated.name = format!("{prefix}_{}", symbol.name).into();
            relocated.offset = symbol
                .offset
                .checked_add(section_offset(symbol.section, text_offset, data_offset)?)
                .ok_or(Error::Overflow)?;
            let linked_object = Arc::make_mut(&mut linked.object);
            if symbol_names.contains(&linked_object.layout.symbols, &relocated.name) {
                return Err(Error::Mismatch("private body symbol collision"));
            }
            let handle = linked_object.layout.symbols.insert(relocated);
            symbol_names.record_inserted(&linked_object.layout.symbols, handle);
            handle
        };
        bindings.insert(PrivateObjectSymbolBinding {
            local,
            linked: linked_symbol,
        });
    }
    {
        let linked_relocations = Arc::make_mut(&mut linked.relocations);
        for (_, relocation) in body.relocations.records() {
            let mut relocated = relocation.clone();
            relocated.symbol_handle = remap(&bindings, relocation.symbol_handle)?;
            let origin_symbol = remap(&bindings, relocation.origin.symbol_handle())?;
            relocated.origin = match relocation.origin {
                RelocationOrigin::Instruction {
                    selected_instruction_index,
                    ..
                } => RelocationOrigin::Instruction {
                    function_symbol_handle: origin_symbol,
                    selected_instruction_index,
                },
                RelocationOrigin::SemanticOperation {
                    operation_identity, ..
                } => RelocationOrigin::SemanticOperation {
                    function_symbol_handle: origin_symbol,
                    operation_identity,
                },
                RelocationOrigin::SemanticEdge { edge_identity, .. } => {
                    RelocationOrigin::SemanticEdge {
                        function_symbol_handle: origin_symbol,
                        edge_identity,
                    }
                }
                RelocationOrigin::Materialization { .. } => RelocationOrigin::Materialization {
                    object_symbol_handle: origin_symbol,
                },
            };
            relocated.offset = relocation
                .offset
                .checked_add(section_offset(
                    SymbolSection::Section(relocation.section),
                    text_offset,
                    data_offset,
                )?)
                .ok_or(Error::Overflow)?;
            linked_relocations.push_record(relocated);
        }
    }
    // Unwind rows are function-relative, so composition only renames their symbol.
    {
        let linked_object = Arc::make_mut(&mut linked.object);
        linked_object
            .layout
            .function_unwinds
            .reserve(body.object.layout.function_unwinds.len());
        for unwind in &body.object.layout.function_unwinds {
            linked_object
                .layout
                .function_unwinds
                .push(native_object::FunctionUnwindPlan {
                    symbol: remap(&bindings, unwind.symbol)?,
                    frame: unwind.frame.clone(),
                });
        }
    }
    Arc::make_mut(&mut linked.text_bytes).extend_from_slice(&body.text_bytes);
    Arc::make_mut(&mut linked.data_bytes).extend_from_slice(&body.data_bytes);
    if !linked.data_bytes.is_empty()
        && !linked
            .object
            .layout
            .sections
            .iter()
            .any(|(_, section)| section.kind == SectionKind::Data)
    {
        Arc::make_mut(&mut linked.object)
            .layout
            .sections
            .insert(SectionPlan {
                kind: SectionKind::Data,
                size: linked.data_bytes.len(),
                alignment: 16,
            });
    }
    let function = body
        .function_on_machine(body.entry)
        .ok_or(Error::Mismatch("private body entry function missing"))?;
    let mut function = crate::ObjectPrivateFunctionEntry::from_function(
        function,
        remap(&bindings, function.symbol)?,
        function
            .text_offset
            .checked_add(text_offset)
            .ok_or(Error::Overflow)?,
    );
    if let Some(bridge) = &private.entry_bridge {
        let body_symbol = function.symbol;
        let bridge_offset = align_section(
            linked,
            symbol_names,
            SectionKind::Text,
            &format!("{prefix}_entry"),
        )?;
        let linked_object = Arc::make_mut(&mut linked.object);
        let symbol = private_symbol(
            linked_object,
            symbol_names,
            function_symbols,
            private.identity,
        )?;
        let destination = linked_object.layout.symbols.get_mut(symbol);
        if destination.section != SymbolSection::None {
            return Err(Error::Mismatch("duplicate private entry definition"));
        }
        destination.section = SymbolSection::Section(SectionKind::Text);
        destination.offset = bridge_offset;
        destination.size = bridge.bytes().len();
        Arc::make_mut(&mut linked.text_bytes).extend_from_slice(bridge.bytes());
        Arc::make_mut(&mut linked.relocations).push_record(native_object::RelocationRecord {
            origin: RelocationOrigin::Materialization {
                object_symbol_handle: symbol,
            },
            section: SectionKind::Text,
            offset: bridge_offset
                .checked_add(bridge.call_relocation().offset)
                .ok_or(Error::Overflow)?,
            byte_width: 4,
            symbol_handle: body_symbol,
            addend: 0,
            kind: bridge.call_relocation().kind,
        });
        function.scalar_abi = None;
        function.symbol = symbol;
        function.text_offset = bridge_offset;
        function.byte_count = bridge.bytes().len();
    }
    let mut updated_private_functions = linked.private_functions.to_vec();
    updated_private_functions.push(ObjectCompilerPrivateFunction {
        identity: private.identity,
        source_psi: body.psi,
        function,
        body: Arc::clone(body),
        entry_bridge: private.entry_bridge.clone(),
        entry_effects: private.entry_effects.clone(),
        inbound: private.inbound.clone(),
        inbound_ordinals: private.inbound_ordinals.clone(),
        text_offset,
        data_offset,
        symbol_bindings: bindings,
    });
    linked.private_functions = updated_private_functions.into();
    Ok(())
}

// Pad `.text` to a 64-byte boundary (matching `byte_literals::MAX_LITERAL_ALIGNMENT`
// so composed private bodies keep cache-line-aligned vector constant tables) and
// `.data` to a 16-byte boundary before appending a private body.
// Whenever padding is non-zero we register an explicit `SymbolKind::Object`
// alignment symbol so downstream region inventories never see unclassified gaps.
fn align_section(
    linked: &mut ObjectArtifact,
    symbol_names: &mut SymbolNameIndex,
    section: SectionKind,
    prefix: &str,
) -> Result<usize, Error> {
    let (current_len, alignment) = match section {
        SectionKind::Text => (linked.text_bytes.len(), 64),
        SectionKind::Data => (linked.data_bytes.len(), 16),
        _ => return Err(Error::Unsupported("private object section kind")),
    };
    let padding = (alignment - current_len % alignment) % alignment;
    if padding != 0 {
        let name = format!("{prefix}_{section:?}_alignment");
        let linked_object = Arc::make_mut(&mut linked.object);
        let handle = linked_object.layout.symbols.insert(SymbolPlan {
            name: name.into(),
            section: SymbolSection::Section(section),
            offset: current_len,
            size: padding,
            kind: SymbolKind::Object,
        });
        symbol_names.record_inserted(&linked_object.layout.symbols, handle);
        let bytes = match section {
            SectionKind::Text => Arc::make_mut(&mut linked.text_bytes),
            SectionKind::Data => Arc::make_mut(&mut linked.data_bytes),
            _ => return Err(Error::Unsupported("private object section kind")),
        };
        bytes.resize(current_len.checked_add(padding).ok_or(Error::Overflow)?, 0);
        return Ok(bytes.len());
    }
    Ok(current_len)
}

fn section_offset(section: SymbolSection, text: usize, data: usize) -> Result<usize, Error> {
    match section {
        SymbolSection::Section(SectionKind::Text) => Ok(text),
        SymbolSection::Section(SectionKind::Data) => Ok(data),
        SymbolSection::None => Err(Error::Mismatch(
            "private object has an unresolved non-private symbol",
        )),
        _ => Err(Error::Unsupported("private object section kind")),
    }
}

// Fast path: `append_body` inserts bindings in `body.object.layout.symbols`
// iteration order, so `local.arena_index()` usually lands directly on its slot.
pub(crate) fn remap(
    bindings: &arena::Arena<PrivateObjectSymbolBinding>,
    local: ObjectSymbolHandle,
) -> Result<ObjectSymbolHandle, Error> {
    if local.is_valid()
        && let Some((_, binding)) = bindings.iter_from(local.arena_index() as usize).next()
        && binding.local == local
    {
        return Ok(binding.linked);
    }
    bindings
        .iter()
        .find(|(_, binding)| binding.local == local)
        .map(|(_, binding)| binding.linked)
        .ok_or(Error::Mismatch(
            "private object symbol has no composition binding",
        ))
}

pub(crate) fn require_definitions(object: &ObjectPlan) -> Result<(), Error> {
    for (_, row) in object.layout.function_symbols.iter() {
        if !object.layout.symbols.is_valid(row.symbol) {
            return Err(Error::Mismatch("private symbol missing"));
        }
        let symbol = object.layout.symbols.get(row.symbol);
        if symbol.kind != SymbolKind::Function
            || symbol.section != SymbolSection::Section(SectionKind::Text)
        {
            return Err(Error::Mismatch("missing private function definition"));
        }
    }
    Ok(())
}

pub(crate) struct ObjectNamespace<'artifact> {
    pub artifact: &'artifact ObjectArtifact,
    pub private_function: Option<MachineFunctionIdentity>, // `None` for the root object; `Some` for a composed private body.
    pub text_offset: usize, // Byte base of this namespace inside the linked `.text` section.
    pub data_offset: usize, // Byte base of this namespace inside the linked `.data` section.
    bindings: Option<&'artifact arena::Arena<PrivateObjectSymbolBinding>>, // `None` for the root (identity mapping).
}

impl ObjectNamespace<'_> {
    pub fn text_offset(&self, local: usize) -> Result<usize, diagnostics::Diagnostic> {
        self.text_offset.checked_add(local).ok_or_else(|| {
            diagnostics::Diagnostic::error("private text coordinate overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
        })
    }

    pub fn data_offset(&self, local: usize) -> Result<usize, diagnostics::Diagnostic> {
        self.data_offset.checked_add(local).ok_or_else(|| {
            diagnostics::Diagnostic::error("private data coordinate overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
        })
    }
    pub fn symbol(&self, local: ObjectSymbolHandle) -> Result<ObjectSymbolHandle, Error> {
        if let Some(bindings) = self.bindings {
            remap(bindings, local)
        } else {
            Ok(local)
        }
    }
}

pub(crate) fn namespaces(artifact: &ObjectArtifact) -> impl Iterator<Item = ObjectNamespace<'_>> {
    std::iter::once(ObjectNamespace {
        artifact: artifact.composition_source.as_deref().unwrap_or(artifact),
        private_function: None,
        text_offset: 0,
        data_offset: 0,
        bindings: None,
    })
    .chain(
        artifact
            .private_functions
            .iter()
            .map(|private| ObjectNamespace {
                artifact: &private.body,
                private_function: Some(private.identity),
                text_offset: private.text_offset,
                data_offset: private.data_offset,
                bindings: Some(&private.symbol_bindings),
            }),
    )
}

// Exhaustive destructuring ensures any new field added to `ObjectArtifact` is
// consciously compared (or explicitly ignored like `hosted_entry`) during
// composition replay validation.
fn matches_composed_artifact(
    actual: &ObjectArtifact,
    expected: &ObjectArtifact,
    expected_physical_entry: &Option<crate::PhysicalEntryBinding>,
) -> bool {
    let ObjectArtifact {
        emission_input,
        image_data,
        foreign_call_plans,
        imports,
        windows_internet,
        projected,
        hosted_entry: _,
        cohort_dispatch: _,
        physical_entry: _,
        foreign_export_entries: _,
        retained_entry_storage,
        fragment_replay,
        composition_source,
        psi,
        target,
        profile,
        entry,
        cohort_primary_entry,
        object,
        relocations,
        text_bytes,
        data_bytes,
        functions,
        private_functions,
        semantic_code_attribution,
        machine_attribution_ranges,
        text_relocation_spans,
        port_effects,
        boundary_settlements,
        foreign_calls,
        byte_literal_pool,
        native_code_layout_pool,
        code_descriptor_pool,
    } = actual;

    expected.hosted_entry.is_none()
        && expected.cohort_dispatch.is_none()
        && *expected_physical_entry == expected.physical_entry
        && *psi == expected.psi
        && *target == expected.target
        && *profile == expected.profile
        && *entry == expected.entry
        && *cohort_primary_entry == expected.cohort_primary_entry
        && *retained_entry_storage == expected.retained_entry_storage
        && *emission_input == expected.emission_input
        && *image_data == expected.image_data
        && *foreign_call_plans == expected.foreign_call_plans
        && *imports == expected.imports
        && *windows_internet == expected.windows_internet
        && *projected == expected.projected
        && *fragment_replay == expected.fragment_replay
        && *composition_source == expected.composition_source
        && *object == expected.object
        && *relocations == expected.relocations
        && *text_bytes == expected.text_bytes
        && *data_bytes == expected.data_bytes
        && *functions == expected.functions
        && *private_functions == expected.private_functions
        && *semantic_code_attribution == expected.semantic_code_attribution
        && *machine_attribution_ranges == expected.machine_attribution_ranges
        && *text_relocation_spans == expected.text_relocation_spans
        && *port_effects == expected.port_effects
        && *boundary_settlements == expected.boundary_settlements
        && *foreign_calls == expected.foreign_calls
        && *byte_literal_pool == expected.byte_literal_pool
        && *native_code_layout_pool == expected.native_code_layout_pool
        && *code_descriptor_pool == expected.code_descriptor_pool
}

pub(crate) fn validate_composition(artifact: &ObjectArtifact) -> Result<(), Error> {
    let Some(source) = &artifact.composition_source else {
        return Ok(());
    };
    crate::function_fragments::validate_available_object(source)?;
    let origins = crate::entries::private_entry_origin::EntryOrigins::new(artifact)?;
    let mut inputs = Vec::with_capacity(artifact.private_functions.len());
    for private in artifact.private_functions.iter() {
        crate::function_fragments::validate_available_object(&private.body)?;
        origins.verify(private)?;
        crate::entries::callable_entry_transport::validate_entry_transport(private)?;
        inputs.push(PrivateFunctionObject {
            identity: private.identity,
            body: Arc::clone(&private.body),
            entry_bridge: private.entry_bridge.clone(),
            entry_effects: private.entry_effects.clone(),
            inbound: private.inbound.clone(),
            inbound_ordinals: private.inbound_ordinals.clone(),
        });
    }
    let mut expected = compose_private_function_objects(source.as_ref().clone(), &inputs)?;
    if let Some(dispatch) = &artifact.cohort_dispatch
        && let Some(windows_imports) = &dispatch.windows_imports
    {
        Arc::make_mut(&mut expected.imports)
            .join(windows_imports)
            .map_err(Error::Mismatch)?;
    }
    if !matches_composed_artifact(artifact, &expected, &source.physical_entry) {
        return Err(Error::Mismatch(
            "private object composition differs from its artifact-local sources",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

    #[test]
    fn small_identity_map_preserves_first_entry_across_spill_and_growth() {
        let psi = TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([7; 32]),
        };
        let mut map: SmallIdentityMap<usize> = SmallIdentityMap::new();
        for entry_index in 0usize..80 {
            let identity = MachineFunctionIdentity::callback_thunk(psi, entry_index).unwrap();
            assert!(map.insert_if_absent(identity, entry_index));
            assert!(!map.insert_if_absent(identity, entry_index + 1000));
            assert_eq!(map.get(identity), Some(entry_index));
        }
        for entry_index in 0usize..80 {
            let identity = MachineFunctionIdentity::callback_thunk(psi, entry_index).unwrap();
            assert!(map.contains(identity));
            assert_eq!(map.get(identity), Some(entry_index));
        }
        let missing = MachineFunctionIdentity::callback_thunk(psi, 9999).unwrap();
        assert!(!map.contains(missing));
        assert_eq!(map.get(missing), None);
    }

    #[test]
    fn symbol_name_index_tracks_names_across_inline_spill_growth_and_duplicates() {
        let mut symbols: arena::Arena<SymbolPlan> = arena::Arena::new();
        let mut index = SymbolNameIndex::new();

        for entry in 0usize..INLINE_COMPOSITION_INDEX_LIMIT {
            let name = format!("private_sym_{entry}");
            assert!(!index.contains(&symbols, &name));
            let handle = symbols.insert(SymbolPlan {
                name: name.as_str().into(),
                ..SymbolPlan::default()
            });
            index.record_inserted(&symbols, handle);
            assert!(index.slots.is_none());
            assert!(index.contains(&symbols, &name));
        }

        for entry in INLINE_COMPOSITION_INDEX_LIMIT..96usize {
            let name = format!("private_sym_{entry}");
            assert!(!index.contains(&symbols, &name));
            let handle = symbols.insert(SymbolPlan {
                name: name.as_str().into(),
                ..SymbolPlan::default()
            });
            index.record_inserted(&symbols, handle);
            assert!(index.slots.is_some());
            assert!(index.contains(&symbols, &name));
        }

        let occupied_before_duplicate = index.occupied_count;
        let duplicate = symbols.insert(SymbolPlan {
            name: "private_sym_5".into(),
            ..SymbolPlan::default()
        });
        index.record_inserted(&symbols, duplicate);
        assert_eq!(index.occupied_count, occupied_before_duplicate);

        for entry in 0usize..96 {
            let name = format!("private_sym_{entry}");
            assert!(index.contains(&symbols, &name));
        }
        assert!(!index.contains(&symbols, "private_sym_missing"));
    }
}
