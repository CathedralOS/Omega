//! Resolve Build requests for declarations from their authored source scope.

pub mod authored_requests;
mod opaque_representations;
mod root_bindings;
mod root_grants;
pub use opaque_representations::{
    SideTableOpaqueRepresentationSelection, collect_opaque_representations,
    collect_opaque_representations_from_side_tables,
};
pub use root_bindings::{collect_root_bindings, collect_root_bindings_from_side_tables};
pub use root_grants::{
    SideTableAuthoredRootGrant, SideTableRootGrantSubject, collect_product_root_grants,
    collect_product_root_grants_from_side_tables,
};

use crate::declaration_selection::DescribedProductEntry;
use crate::declaration_selection::DescribedProductProvider;
use crate::declaration_selection::DescribedProductSchema;
use crate::declaration_selection::product_operands::{
    ProductStaticEnvironment, ProductStaticOperandGraph,
};
use crate::source_state::TypedTrees;
use semantic_vocabulary::ProgramEntrySourceCatalog;
use source_text::SourceSpan;
use symbols::SymbolHandle;

type MemberOwnerKey = (u32, u32, usize, usize, usize);

const MEMBER_OWNER_INLINE_LIMIT: usize = 16;

fn member_owner_key_hash(owner_key: MemberOwnerKey) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, owner_key)
}

#[derive(Clone)]
struct MemberOwnerTable<V> {
    entries: Vec<(MemberOwnerKey, Vec<V>)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl<V> Default for MemberOwnerTable<V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }
}

impl<V> MemberOwnerTable<V> {
    fn find_entry(&self, owner_key: MemberOwnerKey) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == owner_key);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (member_owner_key_hash(owner_key) as usize) & slot_mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.entries[entry_index].0 == owner_key {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (owner_key, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (member_owner_key_hash(*owner_key) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn get_bucket(&self, owner_key: MemberOwnerKey) -> Option<&[V]> {
        let entry_index = self.find_entry(owner_key)?;
        Some(self.entries[entry_index].1.as_slice())
    }

    fn push_entry(&mut self, owner_key: MemberOwnerKey, value: V) {
        if let Some(entry_index) = self.find_entry(owner_key) {
            self.entries[entry_index].1.push(value);
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push((owner_key, vec![value]));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (member_owner_key_hash(owner_key) as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > MEMBER_OWNER_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
    }
}

/// Typed Product declarations available to a suspended Build query.
#[derive(Clone)]
pub struct ProductDeclarations {
    pub(in crate::driver) typed: std::sync::Arc<TypedTrees>,
    member_owners: MemberOwnerTable<PreparedMemberOwner>,
}

/// A repeated query at the same authored site reuses its exact prepared
/// occurrence. A different argument graph or source author gets its own view.
#[derive(Clone)]
struct PreparedMemberOwner {
    graph: ProductStaticOperandGraph,
    environment: Option<ProductStaticEnvironment>,
    owner: crate::source_state::types::TypeReferenceHandle,
}

impl ProductDeclarations {
    pub(in crate::driver) fn new(typed: std::sync::Arc<TypedTrees>) -> Self {
        Self {
            typed,
            member_owners: Default::default(),
        }
    }

    /// Rejoin a Build query's authored locations to this admitted declaration
    /// frontier. Source correspondence is resolved by the owner of both states.
    pub fn rejoin_product_query_origin(
        &self,
        authored: &crate::source_inputs::SourceMap,
        occurrence: source_text::SourceSpan,
        selecting: Option<source_text::SourceSpan>,
    ) -> Result<(source_text::SourceSpan, Option<source_text::SourceSpan>), String> {
        let author = authored
            .file_at(occurrence)
            .ok_or("Product query lost its authored source occurrence")?;
        let source_map = self
            .typed
            .symbols
            .source_map()
            .ok_or("Product query has no source custody")?;
        let selected = source_map
            .rejoined_source_id(author)
            .ok_or("Product query author lost its admitted source correspondence")?;
        let occurrence = source_text::SourceSpan::new(selected, occurrence.span);
        let selecting = selecting
            .map(|span| {
                let author = authored
                    .file_at(span)
                    .ok_or("declaration query lost its selecting source")?;
                let selected = source_map
                    .rejoined_source_id(author)
                    .ok_or("declaration query lost its selecting source correspondence")?;
                Ok::<_, String>(source_text::SourceSpan::new(selected, span.span))
            })
            .transpose()?;
        Ok((occurrence, selecting))
    }
}

/// Retain the exact lexical machine occurrence that issued a Build selection.
pub fn capture_build_selection_origin(
    symbols: &crate::source_symbols::SymbolTable,
    activation: SymbolHandle,
    author: SymbolHandle,
    occurrence: SourceSpan,
    event_ordinal: Option<u64>,
) -> Result<crate::declaration_selection::BuildSelectionOrigin, &'static str> {
    let activation = crate::source_symbols::retain_declaration(symbols, activation)?;
    let author = crate::source_symbols::retain_declaration(symbols, author)?;
    if author.source().source_id != occurrence.source_id {
        return Err("Build selection occurrence does not belong to its lexical author");
    }
    crate::declaration_selection::BuildSelectionOrigin::from_retained_parts(
        activation,
        author,
        occurrence.span,
        event_ordinal,
    )
}

/// Where a path is read from, and what it may name there.
pub(in super::super) struct ProductScope<'path> {
    pub(in super::super) occurrence: SourceSpan,
    pub(in super::super) path: &'path str,
    qualified: bool,
    file: Option<crate::source_symbols::ImportedProductMember<'path>>,
    dependency: Option<semantic_vocabulary::PackageKeyIdentity>,
}

impl<'path> ProductScope<'path> {
    pub(in super::super) fn new(
        program: &TypedTrees,
        occurrence: SourceSpan,
        name: &'path str,
    ) -> Self {
        let qualified = name.split_once("::");
        let dependency = qualified
            .and_then(|(alias, _)| program.symbols.product_dependency_target(occurrence, alias));
        Self {
            occurrence,
            path: match (qualified, dependency) {
                (Some((_, path)), Some(_)) => path,
                _ => name,
            },
            qualified: qualified.is_some(),
            file: program.symbols.product_file_selection(name, occurrence),
            dependency,
        }
    }

    pub(in super::super) fn contains(
        &self,
        program: &TypedTrees,
        symbol: SymbolHandle,
        is_public: bool,
    ) -> bool {
        if let Some(file) = self.file {
            return file.matches(&program.symbols, self.occurrence, symbol, is_public);
        }
        let matches_path = if self.qualified {
            program.symbols.display_path(symbol, "::") == self.path
        } else {
            program.symbols.name(symbol) == self.path
        };
        let authorized = match self.dependency {
            Some(package) => {
                is_public
                    && program.symbols.symbol_product_package_identity(symbol) == Some(package)
            }
            None => program
                .symbols
                .symbol_source_span(symbol)
                .is_some_and(|span| {
                    program
                        .symbols
                        .same_product_package_instance(self.occurrence, span)
                }),
        };
        matches_path
            && authorized
            && program
                .symbols
                .source_reference_can_describe_product_symbol(self.occurrence, symbol)
    }

    /// The path with its dependency alias removed, as a declaration of any
    /// package would be spelled: used only to say why nothing was selected.
    pub(in super::super) fn probe(name: &str) -> &str {
        name.split_once("::").map_or(name, |(_, path)| path)
    }
}

fn path_text<'path>(path: &'path [u8], role: &str) -> Result<&'path str, String> {
    let name = std::str::from_utf8(path)
        .map_err(|_| format!("product {role} path must be canonical UTF-8"))?;
    if name.is_empty() {
        return Err(format!(
            "product {role} selection requires a non-empty path"
        ));
    }
    Ok(name)
}

/// The one declaration among `declarations` that `path` selects from
/// `occurrence`. `missing` and `hidden` finish the two refusals: nothing of
/// that path exists, or something does and cannot be named from here.
fn select_declaration(
    program: &TypedTrees,
    occurrence: SourceSpan,
    path: &[u8],
    role: &str,
    missing: &str,
    hidden: &str,
    declarations: impl Iterator<Item = (SymbolHandle, bool)>,
) -> Result<SymbolHandle, String> {
    let name = path_text(path, role)?;
    let scope = ProductScope::new(program, occurrence, name);
    let probe = ProductScope::probe(name);
    let mut selected = None;
    let mut inaccessible = false;
    for (symbol, is_public) in declarations {
        inaccessible |= program.symbols.name(symbol) == probe
            || program.symbols.display_path(symbol, "::") == probe;
        if !scope.contains(program, symbol, is_public) {
            continue;
        }
        if selected.replace(symbol).is_some() {
            return Err(format!(
                "product {role} `{name}` is ambiguous within its package"
            ));
        }
    }
    selected.ok_or_else(|| {
        let reason = if inaccessible { hidden } else { missing };
        format!("product {role} `{name}` {reason} this build occurrence's package")
    })
}

impl ProductDeclarations {
    pub fn describe_schema(
        &self,
        occurrence: SourceSpan,
        path: &[u8],
    ) -> Result<DescribedProductSchema, String> {
        let program = self.typed.as_ref();
        let selected = select_declaration(
            program,
            occurrence,
            path,
            "schema",
            "names no data declaration in",
            "is not a data declaration visible from",
            program
                .data_definitions()
                .iter()
                .map(|definition| (definition.symbol, definition.is_public)),
        )?;
        Ok(DescribedProductSchema {
            declaration: crate::source_symbols::retain_declaration(&program.symbols, selected)
                .map_err(str::to_owned)?,
            canonical_path: program.symbols.display_path(selected, "::"),
        })
    }

    pub fn describe_provider(
        &self,
        occurrence: SourceSpan,
        path: &[u8],
    ) -> Result<DescribedProductProvider, String> {
        let program = self.typed.as_ref();
        let selected = select_declaration(
            program,
            occurrence,
            path,
            "provider",
            "names no provider declaration in",
            "is not a provider declaration visible from",
            program
                .conformances()
                .iter()
                .map(|implementation| (implementation.symbol, implementation.is_public)),
        )?;
        Ok(DescribedProductProvider {
            declaration: crate::source_symbols::retain_declaration(&program.symbols, selected)
                .map_err(str::to_owned)?,
            canonical_path: program.symbols.display_path(selected, "::"),
        })
    }

    pub fn describe_entry(
        &self,
        occurrence: SourceSpan,
        path: &[u8],
        slot: &[u8],
        slots: &dyn ProgramEntrySourceCatalog,
    ) -> Result<DescribedProductEntry, String> {
        let program = self.typed.as_ref();
        let slot = std::str::from_utf8(slot)
            .map_err(|_| "product entry slot must be canonical UTF-8".to_owned())?;
        if slot.is_empty() || path.is_empty() {
            return Err("product entry selection requires a non-empty path and slot".to_owned());
        }
        let selected = select_declaration(
            program,
            occurrence,
            path,
            "entry",
            "names no machine in",
            "is not a product declaration visible from",
            program
                .machines()
                .iter()
                .map(|machine| (machine.symbol, machine.is_public)),
        )
        .map_err(|reason| {
            // Two machines of one name: the description does not choose between
            // them by what the slot would accept.
            if reason.ends_with("is ambiguous within its package") {
                format!("{reason}: more than one visible machine has that name")
            } else {
                reason
            }
        })?;
        // The slot must be one the target catalog declares; what it requires of
        // its entry is judged with the entry.
        slots.source_contract(slot)?;
        let machine = program
            .machine(selected)
            .ok_or("product entry lost its machine declaration")?;
        Ok(DescribedProductEntry {
            declaration: crate::source_symbols::retain_declaration(&program.symbols, selected)
                .map_err(str::to_owned)?,
            machine_name: machine.name.as_str().to_owned(),
            slot: slot.to_owned(),
        })
    }

    pub fn describe_parameter(
        &self,
        occurrence: SourceSpan,
        selecting: SourceSpan,
        path: &[u8],
    ) -> Result<semantic_vocabulary::ParameterDescription, String> {
        let program = self.typed.as_ref();
        let declarations = crate::source_state::product_operand::product_candidates(
            program,
            crate::declaration_selection::ProductOperandRole::Formal,
        );
        let selected = select_declaration(
            program,
            occurrence,
            path,
            "parameter",
            "names no formal in",
            "is not a formal visible from",
            declarations.into_iter(),
        )?;
        let author = crate::source_state::product_operand::ProductRequestAuthors::new(program)
            .resolve(selecting)?;
        crate::source_state::reflection::construction::product_parameter_description_identity(
            program,
            selected,
            author,
            occurrence,
            path_text(path, "parameter")?,
        )
    }

    fn prepare_member_owner(
        &mut self,
        authored: &crate::source_inputs::SourceMap,
        graph: Option<&ProductStaticOperandGraph>,
        environment: Option<&ProductStaticEnvironment>,
        path: &[u8],
        author: SymbolHandle,
        occurrence: SourceSpan,
    ) -> Result<Option<crate::source_state::types::TypeReferenceHandle>, String> {
        let Some(graph) = graph else {
            return Ok(None);
        };
        if crate::source_state::product_operand::formation::selected_member_path(graph)?.as_bytes()
            != path
        {
            return Err("Product member path differs from its original static application".into());
        }
        let mut graph = graph.clone();
        let mut environment = environment.cloned();
        let receiving = self
            .typed
            .symbols
            .source_map()
            .ok_or("Product member query lost its source inventory")?;
        let mut missing = false;
        let mut rejoin = |span: SourceSpan| match authored
            .file_at(span)
            .and_then(|original| receiving.rejoined_source_id(original))
        {
            Some(selected) => SourceSpan::new(selected, span.span),
            None => {
                missing = true;
                span
            }
        };
        graph.remap_source_spans(&mut rejoin);
        if let Some(environment) = &mut environment {
            environment.remap_source_spans(rejoin);
        }
        if missing {
            return Err(
                "an applied Product member lost the source correspondence of an argument".into(),
            );
        }
        let owner_key = (
            author.arena_index(),
            author.generation(),
            occurrence.source_id.0,
            occurrence.span.start,
            occurrence.span.end,
        );
        if let Some(bucket) = self.member_owners.get_bucket(owner_key)
            && let Some(prepared) = bucket
                .iter()
                .find(|prepared| prepared.graph == graph && prepared.environment == environment)
        {
            return Ok(Some(prepared.owner));
        }
        let owner = crate::source_state::product_operand::formation::prepare_member_owner(
            std::sync::Arc::make_mut(&mut self.typed),
            &graph,
            environment.as_ref(),
            author,
            occurrence,
        )?;
        let prepared = PreparedMemberOwner {
            graph,
            environment,
            owner,
        };
        self.member_owners.push_entry(owner_key, prepared);
        Ok(Some(owner))
    }

    pub fn describe_field(
        &mut self,
        authored: &crate::source_inputs::SourceMap,
        graph: Option<&ProductStaticOperandGraph>,
        environment: Option<&ProductStaticEnvironment>,
        occurrence: SourceSpan,
        selecting: SourceSpan,
        path: &[u8],
    ) -> Result<semantic_vocabulary::FieldInfoDescription, String> {
        let program = self.typed.as_ref();
        let declarations = crate::source_state::product_operand::product_candidates(
            program,
            crate::declaration_selection::ProductOperandRole::Field,
        );
        let selected = select_declaration(
            program,
            occurrence,
            path,
            "field",
            "names no field in",
            "is not a field visible from",
            declarations.into_iter(),
        )?;
        let author = crate::source_state::product_operand::ProductRequestAuthors::new(program)
            .resolve(selecting)?;
        let owner =
            self.prepare_member_owner(authored, graph, environment, path, author, occurrence)?;
        crate::source_state::reflection::construction::product_field_description_identity(
            self.typed.as_ref(),
            selected,
            owner,
            author,
            occurrence,
            path_text(path, "field")?,
        )
    }

    pub fn describe_case(
        &mut self,
        authored: &crate::source_inputs::SourceMap,
        graph: Option<&ProductStaticOperandGraph>,
        environment: Option<&ProductStaticEnvironment>,
        occurrence: SourceSpan,
        selecting: SourceSpan,
        path: &[u8],
    ) -> Result<semantic_vocabulary::CaseInfoDescription, String> {
        let program = self.typed.as_ref();
        let declarations = crate::source_state::product_operand::product_candidates(
            program,
            crate::declaration_selection::ProductOperandRole::Case,
        );
        let selected = select_declaration(
            program,
            occurrence,
            path,
            "case",
            "names no case in",
            "is not a case visible from",
            declarations.into_iter(),
        )?;
        let author = crate::source_state::product_operand::ProductRequestAuthors::new(program)
            .resolve(selecting)?;
        let owner =
            self.prepare_member_owner(authored, graph, environment, path, author, occurrence)?;
        crate::source_state::reflection::construction::product_case_description_identity(
            self.typed.as_ref(),
            selected,
            owner,
            author,
            occurrence,
            path_text(path, "case")?,
        )
    }
}

#[cfg(test)]
mod member_owner_table_tests {
    use super::*;

    #[test]
    fn member_owner_table_groups_buckets_across_rehash() {
        let mut table: MemberOwnerTable<u64> = MemberOwnerTable::default();
        for step in 0u32..36 {
            let owner_key = (
                step,
                1,
                step as usize,
                (step * 4) as usize,
                (step * 4 + 3) as usize,
            );
            table.push_entry(owner_key, u64::from(step) * 10);
            table.push_entry(owner_key, u64::from(step) * 10 + 1);
        }
        assert!(table.slots.is_some());
        for step in 0u32..36 {
            let owner_key = (
                step,
                1,
                step as usize,
                (step * 4) as usize,
                (step * 4 + 3) as usize,
            );
            assert_eq!(
                table.get_bucket(owner_key),
                Some(&[u64::from(step) * 10, u64::from(step) * 10 + 1][..])
            );
        }
        assert_eq!(table.get_bucket((999, 1, 0, 0, 1)), None);
    }
}
