// We resolve Build requests for Product declarations from their authored source
// scope directly over frozen `SyntaxTrees` + Stage 02 `ResolvedSideTable` +
// `SourceMap`. `SideTableProductScope` resolves any `|alias|` prefix through
// `ProductNames`, pins the occurrence's package identity (or package root when
// unnamed), and enforces same-package or `public` visibility. The four
// submodules each handle one Build request family: `authored_requests` indexes
// declared requests by `(source_id, start, end)` and authenticates their
// enclosing Build-scope machine; `opaque_representations` validates
// opaque-to-carrier mappings and carrier inertness; `root_bindings` resolves
// entry machines for each bound slot; and `root_grants` resolves boundary
// acceptance subjects.

// Scope boundary: this module only checks declaration identity, visibility, and
// local static structure (inertness, multiplicity, unique resolution). Entry
// signature matching belongs to `entries/entry_shapes`, and package trust
// settlement happens later in the lowered-form checker.

#[cfg(test)]
use semantic_vocabulary::ProgramEntrySourceCatalog;
pub mod authored_requests;
pub(crate) mod opaque_representations;
mod root_bindings;
mod root_grants;
pub use opaque_representations::{
    SideTableOpaqueRepresentationSelection, collect_opaque_representations_from_side_tables,
};
pub use root_bindings::collect_root_bindings_from_side_tables;
pub use root_grants::{
    SideTableAuthoredRootGrant, SideTableRootGrantSubject,
    collect_product_root_grants_from_side_tables,
};

use source_text::SourceSpan;

#[cfg(test)]
type MemberOwnerKey = (u32, u32, usize, usize, usize);

#[cfg(test)]
const MEMBER_OWNER_INLINE_LIMIT: usize = 16;

#[cfg(test)]
const EMPTY_MEMBER_OWNER_SLOT: u32 = u32::MAX;

#[cfg(test)]
fn member_owner_key_hash(owner_key: MemberOwnerKey) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, owner_key)
}

#[cfg(test)]
#[derive(Clone)]
struct MemberOwnerTable<V> {
    entries: Vec<(MemberOwnerKey, Vec<V>)>,
    slots: Option<std::sync::Arc<[u32]>>,
}

#[cfg(test)]
impl<V> Default for MemberOwnerTable<V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }
}

#[cfg(test)]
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
            let entry_slot = slots[slot_position];
            if entry_slot == EMPTY_MEMBER_OWNER_SLOT {
                return None;
            }
            let entry_index = entry_slot as usize;
            if self.entries[entry_index].0 == owner_key {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![EMPTY_MEMBER_OWNER_SLOT; slot_count];
        let slot_mask = slot_count - 1;
        for (entry_index, (owner_key, _)) in self.entries.iter().enumerate() {
            let entry_slot = u32::try_from(entry_index).expect("member owner table index fits u32");
            assert!(
                entry_slot != EMPTY_MEMBER_OWNER_SLOT,
                "member owner table index collides with empty slot sentinel"
            );
            let mut slot_position = (member_owner_key_hash(*owner_key) as usize) & slot_mask;
            while slots[slot_position] != EMPTY_MEMBER_OWNER_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = entry_slot;
        }
        self.slots = Some(std::sync::Arc::from(slots));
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
        if let Some(slot_count) = self.slots.as_ref().map(|slots| slots.len()) {
            if self.entries.len() * 2 >= slot_count {
                let next_slot_count = (slot_count * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else if let Some(slots) = self.slots.as_mut().and_then(std::sync::Arc::get_mut) {
                let entry_slot =
                    u32::try_from(entry_index).expect("member owner table index fits u32");
                assert!(
                    entry_slot != EMPTY_MEMBER_OWNER_SLOT,
                    "member owner table index collides with empty slot sentinel"
                );
                let slot_mask = slots.len() - 1;
                let mut slot_position = (member_owner_key_hash(owner_key) as usize) & slot_mask;
                while slots[slot_position] != EMPTY_MEMBER_OWNER_SLOT {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = entry_slot;
            } else {
                self.rebuild_slots(slot_count);
            }
        } else if self.entries.len() > MEMBER_OWNER_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
    }
}

#[cfg(test)]
struct ProductScope;
#[cfg(test)]
impl ProductScope {
    /// The path with its dependency alias removed, as a declaration of any
    /// package would be spelled: used only to say why nothing was selected.
    pub(in super::super) fn probe(name: &str) -> &str {
        name.split_once("::").map_or(name, |(_, path)| path)
    }
}

#[cfg(test)]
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
#[cfg(test)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableDescribedDeclaration {
    pub symbol_id: symbol_resolved_trees::side_table::SymbolId,
    pub canonical_path: Box<str>,
    pub name: Box<str>,
}

/// A program entry machine selected directly from frozen `SyntaxTrees` and
/// `ResolvedSideTable`, paired with its validated target entry slot.
#[cfg(test)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableDescribedEntry {
    pub symbol_id: symbol_resolved_trees::side_table::SymbolId,
    pub machine_name: Box<str>,
    pub canonical_path: Box<str>,
    pub slot: Box<str>,
}

/// Determines whether a declaration
/// in frozen `SyntaxTrees` is named by `path` and visible from `occurrence`
/// using only `SourceMap` package custody and item visibility.
pub(in super::super) struct SideTableProductScope<'path> {
    pub(in super::super) path: &'path str, // Unqualified declaration name after stripping any `|alias|` prefix.
    occurrence_package: Option<semantic_vocabulary::PackageKeyIdentity>, // Package owning the Build occurrence, if named.
    occurrence_root: Option<Box<std::path::Path>>, // Fallback package root used when both occurrence and item are unnamed.
    has_occurrence_file: bool, // False when the occurrence span has no file or `ProductNames::resolve` failed.
    target: Option<source_text::SourceId>, // Pinned Product file when the authored path used a `|alias|` prefix.
}

impl<'path> SideTableProductScope<'path> {
    pub(in super::super) fn new(
        source_map: &crate::source_inputs::SourceMap,
        resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
        occurrence: SourceSpan,
        name: &'path str,
    ) -> Self {
        let rejoined = source_map
            .get(occurrence.source_id)
            .and_then(|original| source_map.rejoined_source_id(original))
            .map_or(occurrence, |source| {
                SourceSpan::new(source, occurrence.span)
            });
        let file = source_map.file_at(rejoined);
        let names = crate::compile_product::ProductNames {
            sources: source_map,
            resolved,
        };
        let selection = names.resolve(occurrence.source_id, name);
        let (target, path) = selection.unwrap_or((None, ""));
        Self {
            target,
            path,
            occurrence_package: file.and_then(|entry| entry.package_identity),
            occurrence_root: file.map(|entry| entry.package_root.clone()),
            has_occurrence_file: file.is_some() && selection.is_ok(),
        }
    }

    pub(in super::super) fn leaf_name(&self) -> &'path str {
        self.path
    }

    pub(in super::super) fn name_matches(&self, item_name: &str) -> bool {
        item_name == self.path
    }

    pub(in super::super) fn contains(
        &self,
        source_map: &crate::source_inputs::SourceMap,
        item_name: &str,
        item_span: SourceSpan,
        is_public: bool,
    ) -> bool {
        if !self.has_occurrence_file
            || !self.name_matches(item_name)
            || self
                .target
                .is_some_and(|source| source != item_span.source_id)
        {
            return false;
        }
        let Some(item_file) = source_map.file_at(item_span) else {
            return false;
        };
        let same_package = match (self.occurrence_package, item_file.package_identity) {
            (Some(left), Some(right)) => left == right,
            (None, None) => self.occurrence_root.as_deref().is_some_and(|root| {
                root == item_file.package_root.as_ref()
                    || item_file.package_root.starts_with(root)
                    || root == std::path::Path::new(".")
            }),
            _ => false,
        };
        same_package || is_public
    }
}

#[inline]
fn fnv1a_name_hash(name: &str) -> u64 {
    let mut hash = 0xcbf29ce484222325u64;
    for &byte in name.as_bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

/// Flat hash-bucketed index mapping root declaration leaf names to their
/// `ItemHandle`s so policy collectors resolve requests in O(1) instead of
/// rescanning `syntax.root_item_handles()` per request.
pub(crate) struct RootNameIndex {
    heads: arena::FlatFnvMap<u64, u32>,
    nodes: Vec<(syntax_trees::item::ItemHandle, u32)>,
}

impl RootNameIndex {
    pub(crate) fn new() -> Self {
        Self {
            heads: arena::FlatFnvMap::new(),
            nodes: Vec::new(),
        }
    }

    pub(crate) fn insert(&mut self, name: &str, handle: syntax_trees::item::ItemHandle) {
        let key = fnv1a_name_hash(name);
        let prev = self.heads.get(key).copied().unwrap_or(u32::MAX);
        let slot = self.nodes.len() as u32;
        self.nodes.push((handle, prev));
        self.heads.insert(key, slot);
    }

    pub(crate) fn iter_named<'a>(
        &'a self,
        name: &str,
    ) -> impl Iterator<Item = syntax_trees::item::ItemHandle> + 'a {
        let mut cursor = self
            .heads
            .get(fnv1a_name_hash(name))
            .copied()
            .unwrap_or(u32::MAX);
        std::iter::from_fn(move || {
            if cursor == u32::MAX {
                return None;
            }
            let (handle, next) = self.nodes[cursor as usize];
            cursor = next;
            Some(handle)
        })
    }
}

/// Resolves Build declaration queries over frozen `SyntaxTrees`,
/// `DenseSyntaxIndex`, `ResolvedSideTable`, and `SourceMap`.
#[cfg(test)]
#[derive(Clone)]
pub struct SideTableProductDeclarations {
    syntax: std::sync::Arc<syntax_trees::SyntaxTrees>,
    dense_index: std::sync::Arc<syntax_trees::DenseSyntaxIndex>,
    resolved: std::sync::Arc<symbol_resolved_trees::side_table::ResolvedSideTable>,
    source_map: std::sync::Arc<crate::source_inputs::SourceMap>,
}

#[cfg(test)]
impl SideTableProductDeclarations {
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
        let scope = SideTableProductScope::new(&self.source_map, &self.resolved, occurrence, name);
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
                canonical_path: Box::from(item_name),
                name: Box::from(item_name),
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
            slot: Box::from(slot),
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

        let declarations = SideTableProductDeclarations::new(
            Arc::new(resolved.ast),
            Arc::new(resolved.dense_index),
            Arc::new(resolved.side_table),
            Arc::new(files.clone()),
        );
        let occ_a = SourceSpan::new(sid_a, Span::new(0, 6));

        // Positive: rejoin, same-package schema, cross-package public schema, valid entry + slot.
        let (rejoined, sel) = declarations
            .rejoin_product_query_origin(&files, occ_a, Some(occ_a))
            .expect("rejoin succeeds for admitted source");
        assert_eq!(rejoined, occ_a);
        assert_eq!(sel, Some(occ_a));

        let packet = declarations
            .describe_schema(occ_a, b"Packet")
            .expect("same-package public schema resolves");
        assert_eq!(packet.name.as_ref(), "Packet");
        let local = declarations
            .describe_schema(occ_a, b"LocalOnly")
            .expect("same-package private schema resolves");
        assert_eq!(local.name.as_ref(), "LocalOnly");
        let foreign_pub = declarations
            .describe_schema(occ_a, b"ForeignPublic")
            .expect("cross-package public schema resolves");
        assert_eq!(foreign_pub.name.as_ref(), "ForeignPublic");

        let entry = declarations
            .describe_entry(
                occ_a,
                b"app_entry",
                b"linux_x86_64::ProgramEntry",
                &SingleSlotCatalog,
            )
            .expect("entry resolves with known slot");
        assert_eq!(entry.machine_name.as_ref(), "app_entry");
        assert_eq!(entry.slot.as_ref(), "linux_x86_64::ProgramEntry");

        // Negative twins (fail closed):
        let private_err = declarations
            .describe_schema(occ_a, b"ForeignPrivate")
            .expect_err("private cross-package schema must be refused");
        assert!(private_err.contains("is not a data declaration visible from"));

        let missing_err = declarations
            .describe_schema(occ_a, b"DoesNotExist")
            .expect_err("missing schema must be refused");
        assert!(missing_err.contains("names no data declaration in"));

        let bad_slot_err = declarations
            .describe_entry(occ_a, b"app_entry", b"unknown::Slot", &SingleSlotCatalog)
            .expect_err("unknown entry slot must be refused");
        assert!(bad_slot_err.contains("unknown entry slot"));

        let empty_err = declarations
            .describe_entry(
                occ_a,
                b"",
                b"linux_x86_64::ProgramEntry",
                &SingleSlotCatalog,
            )
            .expect_err("empty entry path must be refused");
        assert!(empty_err.contains("non-empty path and slot"));

        let missing_map = crate::source_inputs::SourceMap::default();
        let rejoin_err = declarations
            .rejoin_product_query_origin(&missing_map, occ_a, None)
            .expect_err("missing authored source must fail closed");
        assert!(rejoin_err.contains("lost its authored source occurrence"));
    }
}
