//! Resolve Build requests for declarations from their authored source scope.

pub mod authored_requests;
mod opaque_representations;
mod root_bindings;
mod root_grants;
#[cfg(feature = "legacy-typed-trees")]
pub use opaque_representations::collect_opaque_representations;
pub use opaque_representations::{
    SideTableOpaqueRepresentationSelection, collect_opaque_representations_from_side_tables,
};
#[cfg(feature = "legacy-typed-trees")]
pub use root_bindings::collect_root_bindings;
pub use root_bindings::collect_root_bindings_from_side_tables;
#[cfg(feature = "legacy-typed-trees")]
pub use root_grants::collect_product_root_grants;
pub use root_grants::{
    SideTableAuthoredRootGrant, SideTableRootGrantSubject,
    collect_product_root_grants_from_side_tables,
};

use crate::declaration_selection::DescribedProductEntry;
use crate::declaration_selection::DescribedProductProvider;
use crate::declaration_selection::DescribedProductSchema;
use crate::declaration_selection::product_operands::{
    ProductStaticEnvironment, ProductStaticOperandGraph,
};
#[cfg(feature = "legacy-typed-trees")]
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
#[cfg(feature = "legacy-typed-trees")]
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

#[cfg(feature = "legacy-typed-trees")]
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
    #[cfg(feature = "legacy-typed-trees")]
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

    #[cfg(feature = "legacy-typed-trees")]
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

#[cfg(feature = "legacy-typed-trees")]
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

#[cfg(feature = "legacy-typed-trees")]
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

/// A schema or provider declaration selected directly from frozen `SyntaxTrees`
/// and `ResolvedSideTable`, anchored to its Stage 02 [`symbol_resolved_trees::side_table::SymbolId`].
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableDescribedDeclaration {
    pub symbol_id: symbol_resolved_trees::side_table::SymbolId,
    pub canonical_path: String,
    pub name: String,
}

/// A program entry machine selected directly from frozen `SyntaxTrees` and
/// `ResolvedSideTable`, paired with its validated target entry slot.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableDescribedEntry {
    pub symbol_id: symbol_resolved_trees::side_table::SymbolId,
    pub machine_name: String,
    pub canonical_path: String,
    pub slot: String,
}

/// Side-table counterpart of [`ProductScope`]: determines whether a declaration
/// in frozen `SyntaxTrees` is named by `path` and visible from `occurrence`
/// using only `SourceMap` package custody and item visibility.
#[allow(dead_code)]
pub(in super::super) struct SideTableProductScope<'path> {
    pub(in super::super) occurrence: SourceSpan,
    pub(in super::super) path: &'path str,
    qualified: bool,
    occurrence_package: Option<semantic_vocabulary::PackageKeyIdentity>,
    occurrence_root: Option<std::path::PathBuf>,
    has_occurrence_file: bool,
}

impl<'path> SideTableProductScope<'path> {
    #[allow(dead_code)]
    pub(in super::super) fn new(
        source_map: &crate::source_inputs::SourceMap,
        occurrence: SourceSpan,
        name: &'path str,
    ) -> Self {
        let file = source_map.file_at(occurrence);
        let qualified = name.contains("::");
        Self {
            occurrence,
            path: name,
            qualified,
            occurrence_package: file.and_then(|entry| entry.package_identity),
            occurrence_root: file.map(|entry| entry.package_root.clone()),
            has_occurrence_file: file.is_some(),
        }
    }

    #[allow(dead_code)]
    pub(in super::super) fn name_matches(&self, item_name: &str) -> bool {
        if self.qualified {
            self.path
                .rsplit_once("::")
                .is_some_and(|(_, leaf)| leaf == item_name)
        } else {
            item_name == self.path
        }
    }

    #[allow(dead_code)]
    pub(in super::super) fn contains(
        &self,
        source_map: &crate::source_inputs::SourceMap,
        item_name: &str,
        item_span: SourceSpan,
        is_public: bool,
    ) -> bool {
        if !self.has_occurrence_file || !self.name_matches(item_name) {
            return false;
        }
        let Some(item_file) = source_map.file_at(item_span) else {
            return false;
        };
        let same_package = match (self.occurrence_package, item_file.package_identity) {
            (Some(left), Some(right)) => left == right,
            (None, None) => self.occurrence_root.as_ref().is_some_and(|root| {
                root == &item_file.package_root
                    || item_file.package_root.starts_with(root)
                    || root == std::path::Path::new(".")
            }),
            _ => false,
        };
        same_package || is_public
    }
}

/// Side-table counterpart of [`ProductDeclarations`]: resolves Build declaration
/// queries directly over frozen `SyntaxTrees`, `DenseSyntaxIndex`,
/// `ResolvedSideTable`, and `SourceMap` with zero `TypedTrees` dependency.
#[allow(dead_code)]
#[derive(Clone)]
pub struct SideTableProductDeclarations {
    syntax: std::sync::Arc<syntax_trees::SyntaxTrees>,
    dense_index: std::sync::Arc<syntax_trees::DenseSyntaxIndex>,
    resolved: std::sync::Arc<symbol_resolved_trees::side_table::ResolvedSideTable>,
    source_map: std::sync::Arc<crate::source_inputs::SourceMap>,
}

impl SideTableProductDeclarations {
    #[allow(dead_code)]
    pub fn new(
        syntax: std::sync::Arc<syntax_trees::SyntaxTrees>,
        dense_index: std::sync::Arc<syntax_trees::DenseSyntaxIndex>,
        resolved: std::sync::Arc<symbol_resolved_trees::side_table::ResolvedSideTable>,
        source_map: std::sync::Arc<crate::source_inputs::SourceMap>,
    ) -> Self {
        Self {
            syntax,
            dense_index,
            resolved,
            source_map,
        }
    }

    /// Rejoin a Build query's authored locations to this admitted side-table
    /// source frontier.
    #[allow(dead_code)]
    pub fn rejoin_product_query_origin(
        &self,
        authored: &crate::source_inputs::SourceMap,
        occurrence: source_text::SourceSpan,
        selecting: Option<source_text::SourceSpan>,
    ) -> Result<(source_text::SourceSpan, Option<source_text::SourceSpan>), String> {
        let author = authored
            .file_at(occurrence)
            .ok_or("Product query lost its authored source occurrence")?;
        let selected = self
            .source_map
            .rejoined_source_id(author)
            .ok_or("Product query author lost its admitted source correspondence")?;
        let occurrence = source_text::SourceSpan::new(selected, occurrence.span);
        let selecting = selecting
            .map(|span| {
                let author = authored
                    .file_at(span)
                    .ok_or("declaration query lost its selecting source")?;
                let selected = self
                    .source_map
                    .rejoined_source_id(author)
                    .ok_or("declaration query lost its selecting source correspondence")?;
                Ok::<_, String>(source_text::SourceSpan::new(selected, span.span))
            })
            .transpose()?;
        Ok((occurrence, selecting))
    }

    fn select_side_table_declaration<'a>(
        &self,
        occurrence: SourceSpan,
        path: &[u8],
        role: &str,
        missing: &str,
        hidden: &str,
        candidates: impl Iterator<
            Item = (
                symbol_resolved_trees::side_table::SymbolId,
                &'a str,
                SourceSpan,
                bool,
            ),
        >,
    ) -> Result<SideTableDescribedDeclaration, String> {
        let name = path_text(path, role)?;
        let scope = SideTableProductScope::new(&self.source_map, occurrence, name);
        let probe = ProductScope::probe(name);
        let mut selected: Option<SideTableDescribedDeclaration> = None;
        let mut inaccessible = false;
        for (symbol_id, item_name, item_span, is_public) in candidates {
            if item_name == probe {
                inaccessible = true;
            }
            if !scope.contains(&self.source_map, item_name, item_span, is_public) {
                continue;
            }
            let described = SideTableDescribedDeclaration {
                symbol_id,
                canonical_path: item_name.to_owned(),
                name: item_name.to_owned(),
            };
            if selected.replace(described).is_some() {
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

    #[allow(dead_code)]
    pub fn describe_schema(
        &self,
        occurrence: SourceSpan,
        path: &[u8],
    ) -> Result<SideTableDescribedDeclaration, String> {
        let syntax = self.syntax.as_ref();
        let dense_index = self.dense_index.as_ref();
        let resolved = self.resolved.as_ref();
        let candidates = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|handle| {
                let syntax_trees::declarations::Item::Data(definition) = syntax.root_item(handle)
                else {
                    return None;
                };
                let symbol_id = resolved.item_symbol(dense_index, handle)?;
                Some((
                    symbol_id,
                    definition.name.as_str(syntax),
                    definition.name.source_span(),
                    definition.is_public,
                ))
            });
        self.select_side_table_declaration(
            occurrence,
            path,
            "schema",
            "names no data declaration in",
            "is not a data declaration visible from",
            candidates,
        )
    }

    #[allow(dead_code)]
    pub fn describe_provider(
        &self,
        occurrence: SourceSpan,
        path: &[u8],
    ) -> Result<SideTableDescribedDeclaration, String> {
        let syntax = self.syntax.as_ref();
        let dense_index = self.dense_index.as_ref();
        let resolved = self.resolved.as_ref();
        let candidates = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|handle| {
                let syntax_trees::declarations::Item::Conformance(implementation) =
                    syntax.root_item(handle)
                else {
                    return None;
                };
                let symbol_id = resolved.item_symbol(dense_index, handle)?;
                Some((
                    symbol_id,
                    implementation
                        .alias
                        .as_ref()
                        .unwrap_or(&implementation.trait_name)
                        .as_str(syntax),
                    implementation
                        .alias
                        .as_ref()
                        .unwrap_or(&implementation.trait_name)
                        .source_span(),
                    implementation.is_public,
                ))
            });
        self.select_side_table_declaration(
            occurrence,
            path,
            "provider",
            "names no provider declaration in",
            "is not a provider declaration visible from",
            candidates,
        )
    }

    #[allow(dead_code)]
    pub fn describe_entry(
        &self,
        occurrence: SourceSpan,
        path: &[u8],
        slot: &[u8],
        slots: &dyn ProgramEntrySourceCatalog,
    ) -> Result<SideTableDescribedEntry, String> {
        let slot = std::str::from_utf8(slot)
            .map_err(|_| "product entry slot must be canonical UTF-8".to_owned())?;
        if slot.is_empty() || path.is_empty() {
            return Err("product entry selection requires a non-empty path and slot".to_owned());
        }
        let syntax = self.syntax.as_ref();
        let dense_index = self.dense_index.as_ref();
        let resolved = self.resolved.as_ref();
        let candidates = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter_map(|handle| {
                let syntax_trees::declarations::Item::Machine(machine) = syntax.root_item(handle)
                else {
                    return None;
                };
                let symbol_id = resolved.item_symbol(dense_index, handle)?;
                Some((
                    symbol_id,
                    machine.name.as_str(syntax),
                    machine.name.source_span(),
                    machine.is_public,
                ))
            });
        let selected = self
            .select_side_table_declaration(
                occurrence,
                path,
                "entry",
                "names no machine in",
                "is not a product declaration visible from",
                candidates,
            )
            .map_err(|reason| {
                if reason.ends_with("is ambiguous within its package") {
                    format!("{reason}: more than one visible machine has that name")
                } else {
                    reason
                }
            })?;
        slots.source_contract(slot)?;
        Ok(SideTableDescribedEntry {
            symbol_id: selected.symbol_id,
            machine_name: selected.name,
            canonical_path: selected.canonical_path,
            slot: slot.to_owned(),
        })
    }
}

#[cfg(test)]
mod side_table_declaration_lookup_tests {
    use super::*;
    use semantic_vocabulary::{PackageKeyIdentity, ProgramEntrySchema, ProgramEntrySourceContract};
    use source_text::Span;
    use std::path::Path;
    use std::sync::Arc;

    struct SingleSlotCatalog;

    impl ProgramEntrySourceCatalog for SingleSlotCatalog {
        fn source_contract(&self, slot: &str) -> Result<ProgramEntrySourceContract, String> {
            if slot == "linux_x86_64::ProgramEntry" {
                Ok(ProgramEntrySourceContract {
                    owner: "linux_x86_64",
                    slot_name: "ProgramEntry",
                    schema: ProgramEntrySchema::HostedApplication,
                    semantic_arrival_requirement: "run",
                    visible_parameters: &[],
                })
            } else {
                Err(format!("unknown entry slot `{slot}`"))
            }
        }
    }

    #[test]
    fn side_table_product_declarations_resolves_and_fails_closed() {
        let mut files = crate::source_inputs::SourceMap::default();
        let pkg_a = PackageKeyIdentity::from_digest([0x41; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([0x42; 32]).unwrap();
        let src_a = "public data Packet { value: u32 }
data LocalOnly { value: u32 }
public machine app_entry() -> u32 { 0u32 }";
        let src_b = "public data ForeignPublic { value: u32 }
data ForeignPrivate { value: u32 }";
        let sid_a = files
            .add_checked_instance(
                Path::new("pkg_a/main.omg").to_path_buf(),
                src_a,
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let sid_b = files
            .add_checked_instance(
                Path::new("pkg_b/lib.omg").to_path_buf(),
                src_b,
                "pkg_b".into(),
                Some(pkg_b),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;

        let parsed =
            crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![sid_a, sid_b], vec![])
                .unwrap();
        let syntax = Arc::unwrap_or_clone(parsed.syntax.trees);
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        let decls = SideTableProductDeclarations::new(
            Arc::new(resolved.ast),
            Arc::new(resolved.dense_index),
            Arc::new(resolved.side_table),
            Arc::new(files.clone()),
        );
        let occ_a = SourceSpan::new(sid_a, Span::new(0, 6));

        // Positive: rejoin, same-package schema, cross-package public schema, valid entry + slot.
        let (rejoined, sel) = decls
            .rejoin_product_query_origin(&files, occ_a, Some(occ_a))
            .expect("rejoin succeeds for admitted source");
        assert_eq!(rejoined, occ_a);
        assert_eq!(sel, Some(occ_a));

        let packet = decls
            .describe_schema(occ_a, b"Packet")
            .expect("same-package public schema resolves");
        assert_eq!(packet.name, "Packet");
        let local = decls
            .describe_schema(occ_a, b"LocalOnly")
            .expect("same-package private schema resolves");
        assert_eq!(local.name, "LocalOnly");
        let foreign_pub = decls
            .describe_schema(occ_a, b"ForeignPublic")
            .expect("cross-package public schema resolves");
        assert_eq!(foreign_pub.name, "ForeignPublic");

        let entry = decls
            .describe_entry(
                occ_a,
                b"app_entry",
                b"linux_x86_64::ProgramEntry",
                &SingleSlotCatalog,
            )
            .expect("entry resolves with known slot");
        assert_eq!(entry.machine_name, "app_entry");
        assert_eq!(entry.slot, "linux_x86_64::ProgramEntry");

        // Negative twins (fail closed):
        let private_err = decls
            .describe_schema(occ_a, b"ForeignPrivate")
            .expect_err("private cross-package schema must be refused");
        assert!(private_err.contains("is not a data declaration visible from"));

        let missing_err = decls
            .describe_schema(occ_a, b"DoesNotExist")
            .expect_err("missing schema must be refused");
        assert!(missing_err.contains("names no data declaration in"));

        let bad_slot_err = decls
            .describe_entry(occ_a, b"app_entry", b"unknown::Slot", &SingleSlotCatalog)
            .expect_err("unknown entry slot must be refused");
        assert!(bad_slot_err.contains("unknown entry slot"));

        let empty_err = decls
            .describe_entry(
                occ_a,
                b"",
                b"linux_x86_64::ProgramEntry",
                &SingleSlotCatalog,
            )
            .expect_err("empty entry path must be refused");
        assert!(empty_err.contains("non-empty path and slot"));

        let missing_map = crate::source_inputs::SourceMap::default();
        let rejoin_err = decls
            .rejoin_product_query_origin(&missing_map, occ_a, None)
            .expect_err("missing authored source must fail closed");
        assert!(rejoin_err.contains("lost its authored source occurrence"));
    }
}
