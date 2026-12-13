//! Declaration identities, callable scopes, and core-operator tables for selection publication.

use super::SelectionSourceView;
use crate::source_state::TypedTrees;
use crate::source_state::callable_values::RuntimeCallableContractHandle;
use crate::source_state::references::StaticArgumentRole;
use application_identity::type_identity::encoding::callable_declaration_path;
use diagnostics::Diagnostic;
use numerics::intrinsics::CoreIntegerOperatorSignature;
use record_storage::Record;
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
use semantic_vocabulary::source_selections::{
    SelectionBindingKind, SelectionDeclaration, SelectionPurpose, SelectionQuestions,
    SelectionReference,
};
use semantic_vocabulary::{SelectionDeclarationId, TargetMachineCallable};
use symbols::{SymbolHandle, SymbolKind};
use terminal_psi::TerminalModule;

use super::package_callables;
use super::{SymbolRows, refused, selection_context};

const LOWER_HEX_DIGITS: [u8; 16] = *b"0123456789abcdef";

fn append_lower_hex_bytes(destination: &mut String, payload: &[u8]) {
    destination.reserve(payload.len() * 2);
    for &byte in payload {
        destination.push(LOWER_HEX_DIGITS[(byte >> 4) as usize] as char);
        destination.push(LOWER_HEX_DIGITS[(byte & 0x0f) as usize] as char);
    }
}

pub(super) fn intrinsic_identity(value: &impl Record, domain: &str) -> Result<String, Diagnostic> {
    let encoded = record_storage::encode(value, Default::default())
        .map_err(|error| refused(format!("intrinsic identity cannot be retained: {error}")))?;
    let mut identity = String::with_capacity(domain.len() + encoded.len() * 2);
    identity.push_str(domain);
    append_lower_hex_bytes(&mut identity, &encoded);
    Ok(identity)
}

pub(super) struct DeclarationIdentity {
    text: String,
    emitted: bool,
}

impl SymbolRows<DeclarationIdentity> {
    pub(super) fn retain_identity(
        &mut self,
        symbol: SymbolHandle,
        identity: &str,
        emitted: bool,
    ) -> Result<(), Diagnostic> {
        let row = self.get_or_insert_with(symbol, || DeclarationIdentity {
            text: identity.to_owned(),
            emitted,
        })?;
        if row.text != identity {
            return Err(refused(
                "one source declaration has competing checked identities",
            ));
        }
        row.emitted |= emitted;
        Ok(())
    }

    pub(super) fn is_emitted(&self, symbol: SymbolHandle) -> bool {
        self.get(&symbol).is_some_and(|row| row.emitted)
    }
}

#[derive(Default)]
pub(super) struct CallableScope {
    pub(super) contracts: Vec<RuntimeCallableContractHandle>,
    /// Exact (state, opened type) bindings captured by this applied field signature.
    pub(super) package_bindings: Vec<(SymbolHandle, SymbolHandle)>,
}

type WitnessScopeKey = ((u32, u32), (u32, u32), (u32, u32));

fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

fn collect_package_witness_scopes(typed: &TypedTrees) -> Vec<WitnessScopeKey> {
    if typed.package_openings.is_empty() {
        return Vec::new();
    }
    let mut scopes = Vec::new();
    for (_, opening) in typed.package_openings.iter() {
        if !opening.subject.steps.is_empty() {
            continue;
        }
        let crate::source_state::package_openings::PackageSubjectRoot::Binding(owner) =
            opening.subject.root
        else {
            continue;
        };
        let owner_key = symbol_key(owner);
        let state_key = symbol_key(opening.state);
        for (_, witness) in &opening.witnesses {
            if let crate::source_state::types::TypeReferenceNode::Named { symbol: named, .. } =
                typed.type_reference_table.type_reference(*witness)
            {
                scopes.push((owner_key, symbol_key(*named), state_key));
            }
        }
    }
    if scopes.len() > 1 {
        if !scopes.is_sorted() {
            scopes.sort_unstable();
        }
        scopes.dedup();
    }
    scopes
}

const DECLARATION_TABLE_INLINE_LIMIT: usize = 16;

fn callable_declaration_hash(purpose: SelectionPurpose, identity: &str) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, (purpose, identity))
}

#[derive(Default)]
pub(super) struct CallableDeclarationTable {
    hashes: Vec<u64>,
    entries: Vec<((SelectionPurpose, String), SelectionDeclarationId)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl CallableDeclarationTable {
    fn find_entry(
        &self,
        purpose: SelectionPurpose,
        identity: &str,
        entry_hash: u64,
    ) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .hashes
                .iter()
                .enumerate()
                .position(|(entry_index, &existing_hash)| {
                    existing_hash == entry_hash
                        && self.entries[entry_index].0.0 == purpose
                        && self.entries[entry_index].0.1 == identity
                });
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (entry_hash as usize) & slot_mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.hashes[entry_index] == entry_hash
                && self.entries[entry_index].0.0 == purpose
                && self.entries[entry_index].0.1 == identity
            {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &entry_hash) in self.hashes.iter().enumerate() {
            let mut slot_position = (entry_hash as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn get(&self, purpose: SelectionPurpose, identity: &str) -> Option<SelectionDeclarationId> {
        let entry_hash = callable_declaration_hash(purpose, identity);
        let entry_index = self.find_entry(purpose, identity, entry_hash)?;
        Some(self.entries[entry_index].1)
    }

    fn insert(
        &mut self,
        purpose: SelectionPurpose,
        identity: String,
        declaration_id: SelectionDeclarationId,
    ) {
        let entry_hash = callable_declaration_hash(purpose, identity.as_str());
        if let Some(entry_index) = self.find_entry(purpose, identity.as_str(), entry_hash) {
            self.entries[entry_index].1 = declaration_id;
            return;
        }
        let entry_index = self.entries.len();
        self.hashes.push(entry_hash);
        self.entries.push(((purpose, identity), declaration_id));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (entry_hash as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > DECLARATION_TABLE_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
    }
}

fn core_operator_hash(application: CoreIntegerOperatorSignature) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, application)
}

#[derive(Default)]
pub(super) struct CoreOperatorTable {
    entries: Vec<(CoreIntegerOperatorSignature, SelectionDeclarationId)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl CoreOperatorTable {
    fn find_entry(&self, application: CoreIntegerOperatorSignature) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(existing, _)| *existing == application);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (core_operator_hash(application) as usize) & slot_mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.entries[entry_index].0 == application {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (application, _)) in self.entries.iter().copied().enumerate() {
            let mut slot_position = (core_operator_hash(application) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn get(&self, application: CoreIntegerOperatorSignature) -> Option<SelectionDeclarationId> {
        let entry_index = self.find_entry(application)?;
        Some(self.entries[entry_index].1)
    }

    fn insert(
        &mut self,
        application: CoreIntegerOperatorSignature,
        declaration_id: SelectionDeclarationId,
    ) {
        if let Some(entry_index) = self.find_entry(application) {
            self.entries[entry_index].1 = declaration_id;
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push((application, declaration_id));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (core_operator_hash(application) as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > DECLARATION_TABLE_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
    }
}

pub(super) struct Declarations<'source> {
    pub(super) typed: &'source TypedTrees,
    pub(super) build_entry_source: Option<&'source source_admission::SourceFile>,
    pub(super) ids: SymbolRows<SelectionDeclarationId>,
    pub(super) identities: SymbolRows<DeclarationIdentity>,
    pub(super) contracts: SymbolRows<CallableScope>,
    pub(super) callable_declarations: CallableDeclarationTable,
    pub(super) slot_boundaries:
        arena::IdTable<semantic_vocabulary::BoundaryMachineId, Option<SelectionDeclarationId>>,
    pub(super) sources: Vec<(SelectionDeclarationId, source_text::SourceSpan)>,
    pub(super) core_operators: CoreOperatorTable,
    package_witness_scopes: Vec<WitnessScopeKey>,
    scope_scratch: Vec<SymbolHandle>,
}

impl<'source> Declarations<'source> {
    pub(super) fn new(
        source: SelectionSourceView<'source>,
        module: &TerminalModule,
        generated_accessors: &arena::IdSet<semantic_vocabulary::BoundaryMachineId>,
    ) -> Result<Self, Diagnostic> {
        let mut identities = SymbolRows::new(source.source().symbols.symbols().nodes().len());
        let elaboration = &source.elaboration();
        for machine in &module.machines {
            let symbol = elaboration
                .machines
                .get(machine.id)
                .copied()
                .ok_or_else(|| refused("emitted machine has no exact source declaration"))?;
            let declaration = machine
                .declaration
                .as_ref()
                .ok_or_else(|| refused("emitted source machine has no checked declaration"))?;
            let identity = module
                .identities
                .text(declaration.semantic_declaration)
                .ok_or_else(|| refused("checked machine declaration lost its semantic identity"))?;
            identities.retain_identity(symbol, identity, true)?;
        }
        for (boundary, symbol) in elaboration.boundaries.iter() {
            if generated_accessors.contains(boundary) {
                continue;
            }
            let declaration = module
                .boundary_machine(boundary)
                .and_then(|boundary| boundary.declaration.as_ref())
                .ok_or_else(|| refused("source boundary has no exact checked declaration"))?;
            let owner = elaboration.boundary_owners.get(boundary).copied();
            let declaring_trait = source
                .source()
                .trait_machine_signature(*symbol)
                .map(|(trait_definition, _)| trait_definition.symbol);
            // Skip requirements inherited from a parent trait; each boundary
            // slot gets its own slot-qualified identity instead of sharing one.
            if owner.is_some() && declaring_trait.is_some() && owner != declaring_trait {
                continue;
            }
            let identity = module
                .identities
                .text(declaration.source.semantic_declaration)
                .ok_or_else(|| refused("checked boundary lost its semantic identity"))?;
            identities.retain_identity(*symbol, identity, true)?;
        }
        // Reuse the checked identities on anonymous Build records and fields so
        // they keep their invocation-scoped identity.
        let mut fields = Vec::new();
        for source_record in &source.correspondence().records {
            let record = module
                .structural_type(source_record.record)
                .ok_or_else(|| refused("source record has no checked structural declaration"))?;
            let mut retain = |symbol, identity| -> Result<(), Diagnostic> {
                let identity = module
                    .identities
                    .text(identity)
                    .filter(|identity| !identity.is_empty())
                    .ok_or_else(|| {
                        refused("checked source record lost its declaration identity")
                    })?;
                identities.retain_identity(symbol, identity, true)
            };
            retain(source_record.declaration, record.declaration_identity)?;
            if source_record.fields.is_empty() {
                continue;
            }
            fields.clear();
            fields.extend(record.shape.fields());
            if fields.len() > 1 && !fields.is_sorted_by_key(|field| field.id) {
                fields.sort_unstable_by_key(|field| field.id);
            }
            for field in &source_record.fields {
                let position = fields
                    .binary_search_by_key(&field.field, |field| field.id)
                    .map_err(|_| refused("source field has no checked structural declaration"))?;
                retain(field.declaration, fields[position].declaration_identity)?;
            }
        }
        for form in source.selection_forms().flatten() {
            for (symbol, identity) in form.invocation_declarations() {
                if module.identities.invocation_scope().is_none() {
                    return Err(refused(
                        "portable selection contains an invocation declaration",
                    ));
                }
                identities.retain_identity(*symbol, identity, false)?;
            }
        }
        // Index callable contracts once; normalize them lazily only when used.
        let mut contracts: SymbolRows<CallableScope> =
            SymbolRows::new(source.source().symbols.symbols().nodes().len());
        for (handle, contract) in source.source().runtime_callable_contracts.iter() {
            contracts
                .get_or_insert_with(contract.signature.symbol, CallableScope::default)?
                .contracts
                .push(handle);
        }
        package_callables::retain_bindings(source.source(), &mut contracts)?;
        let build_entry_source = module
            .entry
            .and_then(|entry| match entry {
                TargetMachineCallable::Machine(machine) => elaboration.machines.get(machine),
                TargetMachineCallable::Boundary(_) => None,
            })
            .and_then(|symbol| {
                source
                    .source()
                    .symbols
                    .symbol_provenance_source_span(*symbol)
            })
            .and_then(|span| source.source().symbols.source_file(span))
            .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Build);
        let package_witness_scopes = collect_package_witness_scopes(source.source());
        Ok(Self {
            typed: source.source(),
            build_entry_source,
            ids: SymbolRows::new(source.source().symbols.symbols().nodes().len()),
            identities,
            contracts,
            callable_declarations: CallableDeclarationTable::default(),
            slot_boundaries: elaboration.boundaries.map(|_, _| None),
            sources: Vec::new(),
            core_operators: CoreOperatorTable::default(),
            package_witness_scopes,
            scope_scratch: Vec::new(),
        })
    }

    /// Builds a detached table from `typed` without a checked module (tests only).
    #[cfg(test)]
    pub(super) fn detached(typed: &'source TypedTrees) -> Self {
        let count = typed.symbols.symbols().nodes().len();
        Self {
            typed,
            build_entry_source: None,
            ids: SymbolRows::new(count),
            identities: SymbolRows::new(count),
            contracts: SymbolRows::new(count),
            callable_declarations: CallableDeclarationTable::default(),
            slot_boundaries: arena::IdTable::default(),
            sources: Vec::new(),
            core_operators: CoreOperatorTable::default(),
            package_witness_scopes: collect_package_witness_scopes(typed),
            scope_scratch: Vec::new(),
        }
    }

    pub(super) fn core_integer_operator(
        &mut self,
        output: &mut SelectionQuestions,
        application: CoreIntegerOperatorSignature,
    ) -> Result<SelectionDeclarationId, Diagnostic> {
        if !application.is_valid() {
            return Err(refused(
                "core integer operator has an invalid catalog application",
            ));
        }
        if let Some(existing_id) = self.core_operators.get(application) {
            return Ok(existing_id);
        }
        let identity = intrinsic_identity(&application, "core-integer-policy-operator-v1:")?;
        let id = output.declarations.push(SelectionDeclaration {
            identity: identity.clone(),
            callable_identity: Some(identity),
            name: format!("Core integer {:?}", application.operation()),
            custody: DeclarationCustody::Toolchain,
            purpose: SelectionPurpose::Product,
        });
        self.core_operators.insert(application, id);
        Ok(id)
    }

    pub(super) fn slot_boundary_declaration(
        &mut self,
        output: &mut SelectionQuestions,
        boundary: semantic_vocabulary::BoundaryMachineId,
        slot: SymbolHandle,
        requirement: SymbolHandle,
        checked_identity: &str,
    ) -> Result<SelectionDeclarationId, Diagnostic> {
        if let Some(Some(id)) = self.slot_boundaries.get(boundary) {
            return Ok(*id);
        }
        self.valid(slot, "boundary slot declaration")?;
        self.valid(requirement, "inherited boundary requirement")?;
        let custody =
            lowered_source_publication::selection_questions::declaration_custody(self.typed, slot)
                .map_err(refused)?;
        let purpose = self.purpose(slot)?;
        let span = self
            .typed
            .symbols
            .symbol_provenance_source_span(slot)
            .ok_or_else(|| refused("selected boundary slot has no retained source span"))?;
        let name = format!(
            "{}::{}",
            self.typed.symbols.display_path(slot, "::"),
            self.typed.symbols.name(requirement)
        );
        let id = output.declarations.push(SelectionDeclaration {
            identity: checked_identity.to_owned(),
            name,
            custody,
            purpose,
            callable_identity: None,
        });
        self.sources.push((id, span));
        let slot_entry = self
            .slot_boundaries
            .get_mut(boundary)
            .ok_or_else(|| refused("selected boundary slot has no checked boundary row"))?;
        *slot_entry = Some(id);
        Ok(id)
    }

    pub(super) fn source_span(
        &self,
        declaration: SelectionDeclarationId,
    ) -> Result<source_text::SourceSpan, Diagnostic> {
        if let Some(probe) = usize::try_from(declaration.get().saturating_sub(1)).ok()
            && let Some(&(id, span)) = self.sources.get(probe)
            && id == declaration
        {
            return Ok(span);
        }
        self.sources
            .binary_search_by_key(&declaration, |(id, _)| *id)
            .ok()
            .map(|index| self.sources[index].1)
            .ok_or_else(|| refused("captured selection lost its source declaration"))
    }

    pub(super) fn valid(&self, symbol: SymbolHandle, role: &str) -> Result<(), Diagnostic> {
        if !symbol.is_valid() || !self.typed.symbols.symbols().nodes().is_valid(symbol) {
            return Err(refused(format!(
                "source selection {role} has a missing or stale declaration coordinate {symbol:?}"
            )));
        }
        Ok(())
    }

    pub(super) fn purpose(&self, symbol: SymbolHandle) -> Result<SelectionPurpose, Diagnostic> {
        self.valid(symbol, "purpose owner")?;
        let source = self
            .typed
            .symbols
            .symbol_provenance_source_span(symbol)
            .and_then(|span| self.typed.symbols.source_file(span))
            .ok_or_else(|| refused("source declaration has no retained source purpose"))?;
        let purpose = match source.dependency_scope {
            source_provenance::DependencyScope::Build => SelectionPurpose::Build,
            source_provenance::DependencyScope::Product => SelectionPurpose::Product,
        };
        Ok(match (self.build_entry_source, source.package_identity) {
            (Some(entry), Some(owner)) => {
                purpose.for_declaring_package(entry.package_identity, owner)
            }
            _ => purpose,
        })
    }

    pub(super) fn dictionary_symbol(
        &self,
        symbol: SymbolHandle,
    ) -> Result<SymbolHandle, Diagnostic> {
        self.valid(symbol, "declaration")?;
        let kind = self.typed.symbols.get(symbol).kind;
        // Map copied signature parameters back to their authored declaration;
        // the enclosing application already records the concrete argument.
        if matches!(
            kind,
            SymbolKind::Parameter | SymbolKind::TypeParameter | SymbolKind::MachineParameter
        ) && !self.identities.is_emitted(symbol)
        {
            return self.written_declaration(symbol, kind);
        }
        if kind != SymbolKind::State || self.identities.is_emitted(symbol) {
            return Ok(symbol);
        }
        let Some((machine, _)) = self.typed.unique_machine_by_entry_state_symbol(symbol) else {
            let has_entry = self.typed.machine_states_named(symbol).any(|(machine, _)| {
                self.typed
                    .machine_states(machine)
                    .first()
                    .is_some_and(|entry| entry.symbol == symbol)
            });
            if has_entry {
                return Err(refused(format!(
                    "source selection state `{}` ({symbol:?}) has competing registered machine entries; source {:?}",
                    self.typed.symbols.display_path(symbol, "::"),
                    self.typed.symbols.symbol_provenance_source_span(symbol),
                )));
            }
            // Stored signatures have no registered machine; keep their own symbol.
            return Ok(symbol);
        };
        self.valid(machine.symbol, "entry declaration")?;
        if !self.identities.is_emitted(machine.symbol) {
            // Alias to the machine only when that machine was emitted.
            return Ok(symbol);
        }
        if self.purpose(symbol)? != self.purpose(machine.symbol)? {
            return Err(refused(
                "source selection entry changes its owning declaration's purpose",
            ));
        }
        // Map the entry state to its owning machine so both share one row.
        Ok(machine.symbol)
    }

    pub(super) fn identity(&mut self, symbol: SymbolHandle) -> Result<String, Diagnostic> {
        let symbol = self.dictionary_symbol(symbol)?;
        if let Some(identity) = self.identities.get(&symbol) {
            return Ok(identity.text.clone());
        }
        let identity = self
            .typed
            .normalized_hermetic_symbol_identity(symbol)
            .map_err(|detail| {
                super::refused_with(
                    diagnostics::PublicationRefusalKind::DeclarationSelectionMissingProvenance,
                    detail,
                )
            })?;
        self.identities.retain_identity(symbol, &identity, false)?;
        Ok(identity)
    }

    pub(super) fn callable_identity(
        &self,
        symbol: SymbolHandle,
    ) -> Result<Option<String>, Diagnostic> {
        if self.typed.symbols.get(symbol).kind == SymbolKind::CallableContract {
            let contracts = self
                .contracts
                .get(&symbol)
                .ok_or_else(|| refused("callable declaration has no retained full contract"))?;
            let mut identity = None;
            for &contract in &contracts.contracts {
                let candidate = self
                    .typed
                    .runtime_callable_contract_identity(contract, &[])
                    .map_err(|error| refused(format!("callable selection identity: {error}")))?;
                if identity
                    .as_ref()
                    .is_some_and(|previous| previous != &candidate)
                {
                    return Err(refused(
                        "one callable declaration names different retained contracts",
                    ));
                }
                identity = Some(candidate);
            }
            identity
                .map(Some)
                .ok_or_else(|| refused("callable declaration has no contract row"))
        } else {
            Ok(None)
        }
    }

    pub(super) fn written_declaration(
        &self,
        mut symbol: SymbolHandle,
        kind: SymbolKind,
    ) -> Result<SymbolHandle, Diagnostic> {
        // Follow `generated_from` only across symbols of the same kind; a child
        // symbol may point to its parent declaration instead.
        loop {
            let origin = self.typed.symbols.get(symbol).generated_from;
            if !origin.is_valid() {
                return Ok(symbol);
            }
            self.valid(origin, "applied declaration origin")?;
            if origin.arena_index() >= symbol.arena_index() {
                return Err(refused(
                    "applied declaration has no earlier declaration origin",
                ));
            }
            if self.typed.symbols.get(origin).kind != kind {
                return Ok(symbol);
            }
            symbol = origin;
        }
    }

    pub(super) fn declaration(
        &mut self,
        output: &mut SelectionQuestions,
        symbol: SymbolHandle,
    ) -> Result<SelectionDeclarationId, Diagnostic> {
        let symbol = self.dictionary_symbol(symbol)?;
        if let Some(id) = self.ids.get(&symbol) {
            return Ok(*id);
        }
        let callable_identity = self.callable_identity(symbol)?;
        let written = if callable_identity.is_some() {
            self.written_declaration(symbol, SymbolKind::CallableContract)?
        } else {
            symbol
        };
        let occurrence = self.identity(written)?;
        let identity = match &callable_identity {
            Some(meaning) => callable_declaration_path(&occurrence, meaning),
            None => occurrence,
        };
        let custody = lowered_source_publication::selection_questions::declaration_custody(
            self.typed, symbol,
        )
        .map_err(|detail| {
            super::refused_with(
                diagnostics::PublicationRefusalKind::DeclarationSelectionMissingProvenance,
                detail,
            )
        })?;
        let purpose = self.purpose(symbol)?;
        let span = self
            .typed
            .symbols
            .symbol_provenance_source_span(symbol)
            .ok_or_else(|| refused("selected declaration has no retained source span"))?;
        let declaration = SelectionDeclaration {
            identity,
            name: self.typed.symbols.display_path(written, "::"),
            custody,
            purpose,
            callable_identity,
        };
        // Deduplicate callable declarations by purpose and applied identity.
        let id = if declaration.callable_identity.is_some() {
            if let Some(id) = self
                .callable_declarations
                .get(purpose, declaration.identity.as_str())
            {
                if output.declarations.get(id) != Some(&declaration)
                    || self.source_span(id)? != span
                {
                    return Err(refused(
                        "one callable declaration identity has competing source evidence",
                    ));
                }
                self.ids.insert(symbol, id)?;
                return Ok(id);
            }
            let identity_key = declaration.identity.clone();
            let id = output.declarations.push(declaration);
            self.callable_declarations.insert(purpose, identity_key, id);
            id
        } else {
            output.declarations.push(declaration)
        };
        self.sources.push((id, span));
        self.ids.insert(symbol, id)?;
        Ok(id)
    }

    /// Returns the source file path and span for `symbol`.
    pub(super) fn provenance(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(Option<&std::path::PathBuf>, source_text::SourceSpan)> {
        let span = self.typed.symbols.symbol_provenance_source_span(symbol)?;
        Some((
            self.typed.symbols.source_file(span).map(|file| &file.path),
            span,
        ))
    }

    pub(super) fn local_binding(
        &mut self,
        output: &mut SelectionQuestions,
        lexical_owner: SymbolHandle,
        symbol: SymbolHandle,
        declared_owner: SymbolHandle,
    ) -> Result<SelectionReference, Diagnostic> {
        self.valid(symbol, "local binding")?;
        self.valid(lexical_owner, "local binding lexical owner")?;
        self.valid(declared_owner, "local binding declaration owner")
            .map_err(|error| {
                let provenance = self.provenance(symbol);
                selection_context(
                    error,
                    format_args!(
                        "binding {} ({:?}), referenced from {}, source {provenance:?}",
                        self.typed.symbols.display_path(symbol, "::"),
                        self.typed.symbols.get(symbol).kind,
                        self.typed.symbols.display_path(lexical_owner, "::"),
                    ),
                )
            })?;
        if self.typed.symbols.get(symbol).parent != declared_owner {
            return Err(refused(
                "local selection changed its actual declaration owner",
            ));
        }
        let kind = match self.typed.symbols.get(symbol).kind {
            SymbolKind::Parameter | SymbolKind::Local => SelectionBindingKind::Value,
            SymbolKind::TypeParameter if self.typed.proof_parameter_contract(symbol).is_some() => {
                SelectionBindingKind::Proof
            }
            SymbolKind::TypeParameter => SelectionBindingKind::Type,
            SymbolKind::MachineParameter => SelectionBindingKind::Machine,
            SymbolKind::ConformanceParameter => SelectionBindingKind::Conformance,
            SymbolKind::PropositionParameter => SelectionBindingKind::Proof,
            SymbolKind::PropositionMachineParameter => SelectionBindingKind::PropositionMachine,
            _ => return Err(refused("resolved local selection names no actual binding")),
        };
        // Scope an opened package's type witness to the state that opened it.
        let scope_owner = if kind == SelectionBindingKind::Type
            && matches!(
                self.typed.symbols.get(declared_owner).kind,
                SymbolKind::Parameter | SymbolKind::Local
            ) {
            let state = self.typed.symbols.get(declared_owner).parent;
            let key = (
                symbol_key(declared_owner),
                symbol_key(symbol),
                symbol_key(state),
            );
            if self.package_witness_scopes.binary_search(&key).is_ok() {
                state
            } else {
                declared_owner
            }
        } else {
            declared_owner
        };
        // Walk lexical parents to verify visibility, following original
        // templates first and falling back to specialized parents for copied binders.
        self.scope_scratch.clear();
        let typed = self.typed;
        let contracts = &self.contracts;
        let scopes = &mut self.scope_scratch;
        let valid_symbol = |target: SymbolHandle, role: &str| -> Result<(), Diagnostic> {
            if !target.is_valid() || !typed.symbols.symbols().nodes().is_valid(target) {
                return Err(refused(format!(
                    "source selection {role} has a missing or stale declaration coordinate {target:?}"
                )));
            }
            Ok(())
        };
        let mut sees_binding = |follow_copied_parents: bool| -> Result<bool, Diagnostic> {
            let first = scopes.len();
            let mut scope = lexical_owner;
            while scope.is_valid() {
                valid_symbol(scope, "enclosing local scope")?;
                if scopes[first..].contains(&scope) {
                    return Err(refused("local selection has a cyclic lexical scope"));
                }
                scopes.push(scope);
                if scope == scope_owner
                    || typed.machine_by_symbol(scope).is_some_and(|machine| {
                        typed
                            .machine_states(machine)
                            .iter()
                            .any(|state| state.symbol == scope_owner)
                    })
                {
                    return Ok(true);
                }
                scope = if typed.symbols.get(scope).kind == SymbolKind::CallableContract {
                    // Anonymous callable signatures sit at root; get their lexical
                    // parent from the contract record instead.
                    let mut parents = contracts
                        .get(&scope)
                        .into_iter()
                        .flat_map(|row| &row.contracts)
                        .map(|&handle| typed.runtime_callable_contract(handle).lexical_owner);
                    let parent = parents
                        .next()
                        .ok_or_else(|| refused("callable scope has no retained contract"))?;
                    valid_symbol(parent, "callable's enclosing source declaration")?;
                    if parents.any(|other| other != parent) {
                        return Err(refused(
                            "callable scope has ambiguous retained lexical parents",
                        ));
                    }
                    parent
                } else if let Some((owner, _)) = typed.owned_conformance_realization(scope) {
                    owner.symbol
                } else if !follow_copied_parents
                    && let Some(template) =
                        typed.executable_application_template(scope).ok().flatten()
                {
                    template
                } else if !follow_copied_parents
                    && let Some(closed) = typed.closed_requirement_application(scope)
                {
                    closed.template
                } else {
                    typed.symbols.get(scope).parent
                };
            }
            Ok(false)
        };
        let visible = sees_binding(false)?
            || (!matches!(kind, SelectionBindingKind::Value)
                && typed
                    .executable_application_template(declared_owner)
                    .is_ok_and(|application| application.is_some())
                && sees_binding(true)?)
            || (kind == SelectionBindingKind::Type
                && contracts.get(&lexical_owner).is_some_and(|row| {
                    let target_key =
                        super::package_callables::package_binding_sort_key((scope_owner, symbol));
                    row.package_bindings
                        .binary_search_by_key(&target_key, |&existing| {
                            super::package_callables::package_binding_sort_key(existing)
                        })
                        .is_ok()
                }));
        if !visible {
            let description = |symbol: SymbolHandle| {
                (
                    self.typed.symbols.display_path(symbol, "::"),
                    symbol,
                    self.typed.symbols.get(symbol).kind,
                    self.provenance(symbol),
                )
            };
            let visited = self
                .scope_scratch
                .iter()
                .copied()
                .map(description)
                .collect::<Vec<_>>();
            return Err(selection_context(
                super::refused_with(
                    diagnostics::PublicationRefusalKind::DeclarationSelectionOutsideLexicalContext,
                    "selected local binding is outside its actual lexical context",
                ),
                format_args!(
                    "lexical owner {:?}; selected binding {:?}; declared owner {:?}; visited lexical scopes {:?}",
                    description(lexical_owner),
                    description(symbol),
                    description(declared_owner),
                    visited,
                ),
            ));
        }
        Ok(SelectionReference::LocalBinding {
            owner: self.declaration(output, lexical_owner)?,
            kind,
            index: symbol.arena_index(),
            generation: symbol.generation(),
        })
    }

    pub(super) fn symbol_reference(
        &mut self,
        output: &mut SelectionQuestions,
        owner: SymbolHandle,
        symbol: SymbolHandle,
        role: StaticArgumentRole,
    ) -> Result<SelectionReference, Diagnostic> {
        self.valid(symbol, "reference target")?;
        if let Some(atom) = self.typed.symbols.builtin_type_atom(symbol) {
            return Ok(SelectionReference::Intrinsic {
                identity: intrinsic_identity(&atom, "builtin-type-v1:")?,
            });
        }
        // Parameter-width integer families (`u<N>`, `i<N>`) are compiler builtins.
        if let Some(sign) = self.typed.symbols.integer_family(symbol) {
            return Ok(SelectionReference::Intrinsic {
                identity: intrinsic_identity(&sign, "builtin-integer-family-v1:")?,
            });
        }
        if let Some(function) = self.typed.symbols.builtin_function_for_symbol(symbol) {
            return Ok(SelectionReference::Intrinsic {
                identity: intrinsic_identity(&function, "builtin-function-v1:")?,
            });
        }
        if let Some(member) = self.typed.symbols.builtin_type_member(symbol) {
            return Ok(SelectionReference::Intrinsic {
                identity: intrinsic_identity(&member, "builtin-type-member-v1:")?,
            });
        }
        if let Some(declaration) = self.typed.symbols.fixed_core_declaration_for_symbol(symbol) {
            // Built-in core declarations live at fixed root slots with no source file.
            let ordinal = u8::try_from(declaration.ordinal())
                .map_err(|_| refused("fixed core declaration exceeds its closed ordinal"))?;
            return Ok(SelectionReference::Intrinsic {
                identity: intrinsic_identity(&ordinal, "fixed-core-declaration-v1:")?,
            });
        }
        match self.typed.symbols.get(symbol).kind {
            SymbolKind::Parameter
            | SymbolKind::Local
            | SymbolKind::TypeParameter
            | SymbolKind::MachineParameter
            | SymbolKind::ConformanceParameter
            | SymbolKind::PropositionParameter
            | SymbolKind::PropositionMachineParameter
                if role == StaticArgumentRole::ValueDependency =>
            {
                self.local_binding(output, owner, symbol, self.typed.symbols.get(symbol).parent)
            }
            _ => Ok(SelectionReference::Declaration(
                self.declaration(output, symbol)?,
            )),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{append_lower_hex_bytes, intrinsic_identity};
    use std::fmt::Write as _;

    #[test]
    fn append_lower_hex_bytes_matches_format_for_all_byte_values() {
        let all_bytes: Vec<u8> = (0u8..=255u8).collect();
        let mut actual = String::from("domain:");
        append_lower_hex_bytes(&mut actual, &all_bytes);

        let mut expected = String::from("domain:");
        for byte in &all_bytes {
            write!(expected, "{byte:02x}").expect("writing to String cannot fail");
        }
        assert_eq!(actual, expected);

        let mut empty = String::from("prefix:");
        append_lower_hex_bytes(&mut empty, &[]);
        assert_eq!(empty, "prefix:");
    }

    #[test]
    fn intrinsic_identity_prefixes_domain_and_encodes_lower_hex() {
        let value: u8 = 0xab;
        let encoded = record_storage::encode(&value, Default::default()).unwrap();
        let mut expected = String::from("test-domain-v1:");
        for byte in encoded {
            write!(expected, "{byte:02x}").expect("writing to String cannot fail");
        }
        assert_eq!(
            intrinsic_identity(&value, "test-domain-v1:").unwrap(),
            expected
        );
    }

    #[test]
    fn callable_and_core_operator_tables_rehash_cleanly() {
        let mut callables = super::CallableDeclarationTable::default();
        for step in 1u64..=30 {
            let id_build = super::SelectionDeclarationId::new(step * 2).unwrap();
            let id_product = super::SelectionDeclarationId::new(step * 2 + 1).unwrap();
            let identity = format!("callable-id-{step}");
            callables.insert(super::SelectionPurpose::Build, identity.clone(), id_build);
            callables.insert(super::SelectionPurpose::Product, identity, id_product);
        }
        assert!(callables.slots.is_some());
        for step in 1u64..=30 {
            let identity = format!("callable-id-{step}");
            assert_eq!(
                callables.get(super::SelectionPurpose::Build, identity.as_str()),
                super::SelectionDeclarationId::new(step * 2)
            );
            assert_eq!(
                callables.get(super::SelectionPurpose::Product, identity.as_str()),
                super::SelectionDeclarationId::new(step * 2 + 1)
            );
        }
        assert_eq!(
            callables.get(super::SelectionPurpose::Build, "missing-callable"),
            None
        );

        let mut operators = super::CoreOperatorTable::default();
        for width in 1u64..=30 {
            let operand = numerics::intrinsics::CoreIntegerOperand {
                carrier: numerics::integer_carrier::FixedInteger::unsigned(width),
                policy: numerics::arithmetic::ArithmeticDomain::Wrapping,
            };
            let sig = super::CoreIntegerOperatorSignature::select(
                numerics::intrinsics::ScalarBinaryOperation::Add,
                [operand, operand],
            )
            .unwrap();
            let id = super::SelectionDeclarationId::new(width).unwrap();
            operators.insert(sig, id);
        }
        assert!(operators.slots.is_some());
        for width in 1u64..=30 {
            let operand = numerics::intrinsics::CoreIntegerOperand {
                carrier: numerics::integer_carrier::FixedInteger::unsigned(width),
                policy: numerics::arithmetic::ArithmeticDomain::Wrapping,
            };
            let sig = super::CoreIntegerOperatorSignature::select(
                numerics::intrinsics::ScalarBinaryOperation::Add,
                [operand, operand],
            )
            .unwrap();
            assert_eq!(
                operators.get(sig),
                super::SelectionDeclarationId::new(width)
            );
        }
        let absent_operand = numerics::intrinsics::CoreIntegerOperand {
            carrier: numerics::integer_carrier::FixedInteger::unsigned(64),
            policy: numerics::arithmetic::ArithmeticDomain::Wrapping,
        };
        let absent = super::CoreIntegerOperatorSignature::select(
            numerics::intrinsics::ScalarBinaryOperation::Subtract,
            [absent_operand, absent_operand],
        )
        .unwrap();
        assert_eq!(operators.get(absent), None);
    }
}
