#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TypeIdentityId(u32);

/*
    Written under the table's canonical numbering when one is installed
    (`TypeIdentityTable::renumber_canonically`), so the bytes do not depend
    on which checking thread first minted an identity.
*/
impl record_storage::Record for TypeIdentityId {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            let number = match self.slot() {
                None => 0,
                Some(slot) => u32::try_from(output.renumbered::<TypeIdentityId>(slot)? + 1)
                    .map_err(|_| output.error("type identity number overflow"))?,
            };
            record_storage::Record::write(&number, output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| Ok(Self(record_storage::Record::read(input)?)))
    }
}

impl TypeIdentityId {
    pub fn is_valid(self) -> bool {
        self.0 != 0
    }

    pub fn storage_index(self) -> Option<usize> {
        self.slot()
    }

    fn slot(self) -> Option<usize> {
        (self.0 != 0).then(|| self.0 as usize - 1)
    }

    fn from_slot(slot: usize) -> Self {
        Self(slot as u32 + 1)
    }
}

pub type NormalizedTypeIdentity = TypeIdentityId;

#[derive(Default)]
pub struct TypeIdentityTable {
    texts: arena::OwnedTextInterner,
    composites: std::sync::RwLock<std::sync::Arc<CompositeIndex>>,
}

/*
    A compound identity is spelled `tag(part,part,...)`, and most of its
    parts are identities of their own. `composites` finds the identity of a
    compound this table has already spelled by its tag and parts, so asking
    again for a type built from known identities neither spells its text
    nor copies its children's text into it. Each entry stands for one
    distinct structure, minted with its text, and names the identity that
    text interns to; a structure written with a text part where another
    has an identity part reaches the same identity. Only the texts are the
    table's record: the index is rebuilt as identities are asked for again.
*/
const COMPOSITE_FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const COMPOSITE_FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

#[inline]
fn mix_u32(mut hash: u64, value: u32) -> u64 {
    hash ^= u64::from(value);
    hash.wrapping_mul(COMPOSITE_FNV_PRIME)
}

#[inline]
fn mix_bytes(mut hash: u64, bytes: &[u8]) -> u64 {
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(COMPOSITE_FNV_PRIME);
    }
    hash
}

fn hash_composite_parts<'a>(
    tag: &'static str,
    part_count: usize,
    parts: impl Iterator<Item = IdentityPartRef<'a>>,
) -> u64 {
    let mut hash = COMPOSITE_FNV_OFFSET_BASIS;
    hash = mix_u32(hash, tag.len() as u32);
    hash = mix_bytes(hash, tag.as_bytes());
    hash = mix_u32(hash, part_count as u32);
    for part in parts {
        match part {
            IdentityPartRef::Identity(identity) => {
                hash = mix_u32(hash, 0);
                hash = mix_u32(hash, identity.0);
            }
            IdentityPartRef::Text(text) => {
                hash = mix_u32(hash, 1);
                hash = mix_u32(hash, text.len() as u32);
                hash = mix_bytes(hash, text.as_bytes());
            }
        }
    }
    hash
}

#[derive(Clone, Default)]
struct CompositeIndex {
    entries: Vec<(u64, CompositeKey, TypeIdentityId)>,
    buckets: Vec<u32>,
}

impl CompositeIndex {
    fn get_owned(
        &self,
        hash: u64,
        tag: &'static str,
        parts: &[IdentityPart],
    ) -> Option<TypeIdentityId> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == u32::MAX {
                return None;
            }
            let (entry_hash, entry_key, identity) = &self.entries[entry as usize];
            if *entry_hash == hash && entry_key.0.tag == tag && entry_key.0.parts.as_ref() == parts
            {
                return Some(*identity);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn get_refs(
        &self,
        hash: u64,
        tag: &'static str,
        parts: &[IdentityPartRef<'_>],
    ) -> Option<TypeIdentityId> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == u32::MAX {
                return None;
            }
            let (entry_hash, entry_key, identity) = &self.entries[entry as usize];
            if *entry_hash == hash
                && entry_key.0.tag == tag
                && entry_key.0.parts.len() == parts.len()
                && entry_key
                    .0
                    .parts
                    .iter()
                    .zip(parts)
                    .all(|(stored, probe)| stored.as_ref() == *probe)
            {
                return Some(*identity);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, hash: u64, key: CompositeKey, identity: TypeIdentityId) {
        if (self.entries.len() + 1) * 10 > self.buckets.len() * 7 {
            let new_len = if self.buckets.is_empty() {
                16
            } else {
                self.buckets.len() * 2
            };
            self.buckets.clear();
            self.buckets.resize(new_len, u32::MAX);
            let mask = new_len - 1;
            for (index, (entry_hash, _, _)) in self.entries.iter().enumerate() {
                let mut slot = (*entry_hash as usize) & mask;
                while self.buckets[slot] != u32::MAX {
                    slot = (slot + 1) & mask;
                }
                self.buckets[slot] = index as u32;
            }
        }
        let index = self.entries.len();
        self.entries.push((hash, key, identity));
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.buckets[slot] != u32::MAX {
            slot = (slot + 1) & mask;
        }
        self.buckets[slot] = index as u32;
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.entries.len()
    }

    #[cfg(test)]
    fn iter(&self) -> impl Iterator<Item = (&CompositeKey, &TypeIdentityId)> {
        self.entries
            .iter()
            .map(|(_, key, identity)| (key, identity))
    }
}

/// One part of a compound identity: an identity of this table, or text
/// that is not itself one (a name, a length, a region).
#[derive(Clone, PartialEq, Eq)]
pub(crate) enum IdentityPart {
    Identity(TypeIdentityId),
    Text(String),
}

impl IdentityPart {
    fn as_ref(&self) -> IdentityPartRef<'_> {
        match self {
            Self::Identity(identity) => IdentityPartRef::Identity(*identity),
            Self::Text(text) => IdentityPartRef::Text(text),
        }
    }
}

/// Borrowed view of one compound identity part, used to probe the composite
/// cache without allocating a `Vec` or `String` on cache hits.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum IdentityPartRef<'a> {
    Identity(TypeIdentityId),
    Text(&'a str),
}

impl IdentityPartRef<'_> {
    fn to_owned(self) -> IdentityPart {
        match self {
            Self::Identity(identity) => IdentityPart::Identity(identity),
            Self::Text(text) => IdentityPart::Text(text.to_owned()),
        }
    }
}

struct CompositeKeyData {
    tag: &'static str,
    parts: Box<[IdentityPart]>,
}

#[derive(Clone)]
struct CompositeKey(std::sync::Arc<CompositeKeyData>);

impl Clone for TypeIdentityTable {
    fn clone(&self) -> Self {
        // Hold the cache snapshot while capturing text publication, so a
        // concurrent new key cannot name a text beyond this fork's prefix.
        let composites = self
            .composites
            .read()
            .unwrap_or_else(|error| error.into_inner());
        Self {
            texts: self.texts.clone(),
            composites: std::sync::RwLock::new(std::sync::Arc::clone(&composites)),
        }
    }
}

impl PartialEq for TypeIdentityTable {
    fn eq(&self, other: &Self) -> bool {
        self.texts == other.texts
    }
}

impl Eq for TypeIdentityTable {}

impl std::fmt::Debug for TypeIdentityTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TypeIdentityTable")
            .field("texts", &self.texts)
            .finish_non_exhaustive()
    }
}

/*
    Parallel checking passes mint identities into one shared table in the
    order their threads first ask, so the same program numbers them
    differently from run to run. A record of the program is written under
    a canonical numbering instead: the table's texts in sorted order, and
    every `TypeIdentityId` by its text's place there. Equal programs then
    write equal bytes, which exact-key reuse of checked slices needs.
    Reading needs no change; the table comes back in canonical order.
*/
impl record_storage::Record for TypeIdentityTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            let installed = output
                .renumbering_owner::<TypeIdentityId>()
                .map(|(owner, numbers)| (owner, numbers.to_vec()));
            match installed {
                None => record_storage::Record::write(&self.texts, output),
                Some((owner, _)) if owner != self.owner() => {
                    Err(output
                        .error("a second type identity table under another table's numbering"))
                }
                Some((_, numbers)) => self.texts.write_renumbered(output, &numbers),
            }
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let cache_allocation = record_storage::shared_allocation_bytes(
                std::alloc::Layout::new::<CompositeIndex>(),
            )
            .ok_or_else(|| input.error("type identity cache allocation overflow"))?;
            input.allocate(cache_allocation)?;
            Ok(Self {
                texts: record_storage::Record::read(input)?,
                composites: Default::default(),
            })
        })
    }
}

impl TypeIdentityTable {
    fn owner(&self) -> *const () {
        std::ptr::from_ref(self).cast()
    }

    /*
        Installs this table's canonical numbering on `output`; see the
        `Record` implementation. Every identity in the written value must
        come from this table, and none may be minted while it is written.
    */
    pub fn renumber_canonically(&self, output: &mut record_storage::RecordWriter) {
        output.renumber::<TypeIdentityId>(self.owner(), self.texts.sorted_numbering().into());
    }

    pub fn intern(&self, text: &str) -> TypeIdentityId {
        TypeIdentityId::from_slot(self.texts.intern(text))
    }

    pub fn text(&self, identity: TypeIdentityId) -> Option<&str> {
        self.texts.text(identity.slot()?)
    }

    /// The identity of `tag(parts...)`, spelling its text only the first
    /// time this table meets that structure.
    pub(crate) fn intern_composite(
        &self,
        tag: &'static str,
        parts: Vec<IdentityPart>,
    ) -> TypeIdentityId {
        let hash = hash_composite_parts(tag, parts.len(), parts.iter().map(IdentityPart::as_ref));
        if let Some(identity) = self
            .composites
            .read()
            .unwrap_or_else(|error| error.into_inner())
            .get_owned(hash, tag, &parts)
        {
            return identity;
        }
        let identity = self.intern(&self.composite_text(tag, &parts));
        let mut index = self
            .composites
            .write()
            .unwrap_or_else(|error| error.into_inner());
        // Another writer may have installed this key while we spelled it.
        // Existing keys borrow their slice without detaching the index or
        // allocating a key owner. A new key copies directory metadata,
        // retaining every earlier key's slice and text payload.
        if let Some(identity) = index.get_owned(hash, tag, &parts) {
            return identity;
        }
        let key = CompositeKey(std::sync::Arc::new(CompositeKeyData {
            tag,
            parts: parts.into_boxed_slice(),
        }));
        std::sync::Arc::make_mut(&mut index).insert(hash, key, identity);
        identity
    }

    /// Borrowed-part composite lookup that allocates neither a part buffer
    /// nor owned part strings when `tag(parts...)` is already cached.
    pub(crate) fn intern_composite_parts(
        &self,
        tag: &'static str,
        parts: &[IdentityPartRef<'_>],
    ) -> TypeIdentityId {
        let hash = hash_composite_parts(tag, parts.len(), parts.iter().copied());
        if let Some(identity) = self
            .composites
            .read()
            .unwrap_or_else(|error| error.into_inner())
            .get_refs(hash, tag, parts)
        {
            return identity;
        }
        let identity = self.intern(&self.composite_text_parts(tag, parts));
        let mut index = self
            .composites
            .write()
            .unwrap_or_else(|error| error.into_inner());
        if let Some(identity) = index.get_refs(hash, tag, parts) {
            return identity;
        }
        let owned_parts = parts
            .iter()
            .copied()
            .map(IdentityPartRef::to_owned)
            .collect::<Box<[_]>>();
        let key = CompositeKey(std::sync::Arc::new(CompositeKeyData {
            tag,
            parts: owned_parts,
        }));
        std::sync::Arc::make_mut(&mut index).insert(hash, key, identity);
        identity
    }

    /// The text of `tag(parts...)` without interning it.
    pub(crate) fn composite_text(&self, tag: &str, parts: &[IdentityPart]) -> String {
        self.composite_text_iter(tag, parts.len(), parts.iter().map(IdentityPart::as_ref))
    }

    fn composite_text_parts(&self, tag: &str, parts: &[IdentityPartRef<'_>]) -> String {
        self.composite_text_iter(tag, parts.len(), parts.iter().copied())
    }

    fn composite_text_iter<'a>(
        &self,
        tag: &str,
        part_count: usize,
        parts: impl Iterator<Item = IdentityPartRef<'a>> + Clone,
    ) -> String {
        let spelled = |part: IdentityPartRef<'a>| -> &str {
            match part {
                IdentityPartRef::Identity(identity) => self
                    .text(identity)
                    .expect("a part identity was minted by this table"),
                IdentityPartRef::Text(text) => text,
            }
        };
        let parts_len: usize = parts.clone().map(|part| spelled(part).len()).sum();
        let mut output = String::with_capacity(tag.len() + part_count + 1 + parts_len);
        output.push_str(tag);
        output.push('(');
        for (index, each) in parts.enumerate() {
            if index > 0 {
                output.push(',');
            }
            output.push_str(spelled(each));
        }
        output.push(')');
        output
    }

    #[cfg(test)]
    pub(crate) fn composite_count(&self) -> usize {
        self.composites
            .read()
            .unwrap_or_else(|error| error.into_inner())
            .len()
    }

    #[cfg(test)]
    pub(crate) fn text_count(&self) -> usize {
        self.texts.len()
    }

    #[cfg(test)]
    pub fn by_text(&self, text: &str) -> TypeIdentityId {
        self.texts
            .slot(text)
            .map(TypeIdentityId::from_slot)
            .unwrap_or_default()
    }
}

#[cfg(test)]
mod canonical_numbering_tests {
    use super::{IdentityPart, TypeIdentityId, TypeIdentityTable};
    use record_storage::RecordLimits;
    use std::collections::BTreeMap;

    /* A program's identities as checking leaves them: a table, the
    identities its facts name, and a map ordered by identity. */
    #[derive(Default, record_storage::Record)]
    struct Checked {
        identities: TypeIdentityTable,
        named: Vec<TypeIdentityId>,
        by_identity: BTreeMap<TypeIdentityId, u32>,
    }

    #[test]
    fn identity_table_equality_resolves_the_text_at_each_slot() {
        let first = TypeIdentityTable::default();
        let second = TypeIdentityTable::default();
        assert_eq!(first.intern("left"), second.intern("right"));
        assert_ne!(first, second);
        assert_eq!(first, first.clone());
    }

    const NAMED: [&str; 3] = ["b", "a", "c"];

    fn checked(minted: &[&str]) -> Checked {
        let identities = TypeIdentityTable::default();
        for text in minted {
            identities.intern(text);
        }
        let named: Vec<_> = NAMED.iter().map(|text| identities.by_text(text)).collect();
        let by_identity = named
            .iter()
            .zip(0..)
            .map(|(id, place)| (*id, place))
            .collect();
        Checked {
            identities,
            named,
            by_identity,
        }
    }

    fn encoded(checked: &Checked) -> Result<Vec<u8>, record_storage::RecordError> {
        record_storage::encode_with(checked, RecordLimits::default(), |output| {
            checked.identities.renumber_canonically(output)
        })
    }

    #[test]
    fn a_program_whose_threads_minted_in_another_order_writes_equal_bytes() {
        let first = checked(&["a", "b", "c"]);
        let raced = checked(&["c", "a", "b"]);
        assert_ne!(
            first.named, raced.named,
            "the two orders mint other numbers"
        );
        let bytes = encoded(&raced).unwrap();
        assert_eq!(encoded(&first).unwrap(), bytes);
        let read: Checked = record_storage::decode(&bytes, RecordLimits::default()).unwrap();
        for (identity, text) in read.named.iter().zip(NAMED) {
            assert_eq!(read.identities.text(*identity), Some(text));
        }
        let places: Vec<u32> = NAMED
            .iter()
            .map(|text| read.by_identity[&read.identities.by_text(text)])
            .collect();
        assert_eq!(places, [0, 1, 2]);
    }

    #[test]
    fn a_second_table_under_the_first_tables_numbering_is_refused() {
        #[derive(record_storage::Record)]
        struct Two {
            first: TypeIdentityTable,
            second: TypeIdentityTable,
        }
        let two = Two {
            first: checked(&["a"]).identities,
            second: checked(&["a", "b"]).identities,
        };
        let written = record_storage::encode_with(&two, RecordLimits::default(), |output| {
            two.first.renumber_canonically(output)
        });
        assert!(written.is_err());
    }

    #[test]
    fn an_identity_minted_after_the_numbering_was_taken_is_refused() {
        let checked = checked(&["a", "b", "c"]);
        let mut output = record_storage::RecordWriter::new(RecordLimits::default());
        checked.identities.renumber_canonically(&mut output);
        let late = checked.identities.intern("d");
        assert!(record_storage::Record::write(&late, &mut output).is_err());
    }

    #[test]
    fn new_composite_keys_share_the_retained_key_payloads() {
        let parent = TypeIdentityTable::default();
        let atom = parent.intern("atom");
        let compound = parent.intern_composite(
            "retained",
            vec![
                IdentityPart::Identity(atom),
                IdentityPart::Text("retained text".repeat(16)),
            ],
        );
        let child = parent.clone();
        child.intern_composite("new", vec![IdentityPart::Text("new output".into())]);
        let parent_cache = parent.composites.read().unwrap();
        let child_cache = child.composites.read().unwrap();
        let parent_key = parent_cache
            .iter()
            .find(|(_, identity)| **identity == compound)
            .unwrap()
            .0;
        let child_key = child_cache
            .iter()
            .find(|(_, identity)| **identity == compound)
            .unwrap()
            .0;
        assert!(std::ptr::eq(
            parent_key.0.parts.as_ptr(),
            child_key.0.parts.as_ptr()
        ));
        let IdentityPart::Text(parent_text) = &parent_key.0.parts[1] else {
            panic!("retained text part")
        };
        let IdentityPart::Text(child_text) = &child_key.0.parts[1] else {
            panic!("retained text part")
        };
        assert!(std::ptr::eq(parent_text.as_ptr(), child_text.as_ptr()));
        assert_eq!(parent_cache.len(), 1);
        assert_eq!(child_cache.len(), 2);
        assert_eq!(parent.by_text("atom"), atom);
        assert_eq!(child.by_text("atom"), atom);
    }

    #[test]
    fn identity_forks_share_text_and_cache_until_new_composites_need_private_keys() {
        let parent = TypeIdentityTable::default();
        let atom = parent.intern("atom");
        let compound = parent.intern_composite("tag", vec![IdentityPart::Identity(atom)]);
        let child = parent.clone();
        assert!(std::ptr::eq(
            parent.text(atom).unwrap(),
            child.text(atom).unwrap()
        ));
        let cache_pointer =
            |table: &TypeIdentityTable| std::sync::Arc::as_ptr(&table.composites.read().unwrap());
        let parent_cache = cache_pointer(&parent);
        let child_cache = cache_pointer(&child);
        assert_eq!(parent_cache, child_cache);
        assert_eq!(
            child.intern_composite("tag", vec![IdentityPart::Identity(atom)]),
            compound
        );
        assert_eq!(cache_pointer(&child), parent_cache);
        let parent_only = parent.intern("parent-only");
        let child_only = child.intern("child-only");
        assert_eq!(
            parent_only, child_only,
            "forks keep independent append numbering"
        );
        assert!(!child.by_text("parent-only").is_valid());
        child.intern_composite("tag", vec![IdentityPart::Identity(child_only)]);
        assert_eq!(parent.composite_count(), 1);
        assert_eq!(child.composite_count(), 2);
        assert_ne!(cache_pointer(&child), parent_cache);

        let independent = TypeIdentityTable::default();
        independent.intern("child-only");
        independent.intern_composite("tag", vec![IdentityPart::Text("child-only".into())]);
        independent.intern("atom");
        independent.intern_composite("tag", vec![IdentityPart::Text("atom".into())]);
        let encoded = |table: &TypeIdentityTable| {
            record_storage::encode_with(table, RecordLimits::default(), |output| {
                table.renumber_canonically(output)
            })
            .unwrap()
        };
        assert_eq!(encoded(&child), encoded(&independent));
    }

    #[test]
    fn identity_decoder_charges_the_empty_shared_cache_before_constructing_it() {
        fn minimum_allocation<T: record_storage::Record>(bytes: &[u8]) -> usize {
            let mut lower = 0;
            let mut upper = 4096;
            assert!(
                record_storage::decode::<T>(
                    bytes,
                    RecordLimits {
                        allocation: upper,
                        ..Default::default()
                    }
                )
                .is_ok()
            );
            while lower < upper {
                let candidate = lower + (upper - lower) / 2;
                if record_storage::decode::<T>(
                    bytes,
                    RecordLimits {
                        allocation: candidate,
                        ..Default::default()
                    },
                )
                .is_ok()
                {
                    upper = candidate;
                } else {
                    lower = candidate + 1;
                }
            }
            lower
        }
        let bytes =
            record_storage::encode(&TypeIdentityTable::default(), Default::default()).unwrap();
        let text_allocation = minimum_allocation::<arena::OwnedTextInterner>(&bytes);
        let cache_allocation = record_storage::shared_allocation_bytes(std::alloc::Layout::new::<
            super::CompositeIndex,
        >())
        .unwrap();
        let required = text_allocation + cache_allocation;
        assert_eq!(minimum_allocation::<TypeIdentityTable>(&bytes), required);
        assert!(
            record_storage::decode::<TypeIdentityTable>(
                &bytes,
                RecordLimits {
                    allocation: required - 1,
                    ..Default::default()
                }
            )
            .is_err()
        );
        assert!(
            record_storage::decode::<TypeIdentityTable>(
                &bytes,
                RecordLimits {
                    allocation: required,
                    ..Default::default()
                }
            )
            .is_ok()
        );
    }

    #[test]
    fn borrowed_composite_lookup_shares_entries_with_owned_inserts() {
        let table = TypeIdentityTable::default();
        let inner = table.intern("named(name(u64))");
        let borrowed = table.intern_composite_parts(
            "ref",
            &[
                super::IdentityPartRef::Identity(inner),
                super::IdentityPartRef::Text("elided"),
            ],
        );
        assert_eq!(table.composite_count(), 1);
        let owned = table.intern_composite(
            "ref",
            vec![
                IdentityPart::Identity(inner),
                IdentityPart::Text("elided".to_owned()),
            ],
        );
        assert_eq!(borrowed, owned);
        assert_eq!(table.composite_count(), 1);
        assert_eq!(table.text(borrowed), Some("ref(named(name(u64)),elided)"));
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, record_storage::Record)]
pub struct NormalizedResultDispatchSet {
    pub(crate) terms: Vec<NormalizedDomainTerm>,
}

impl NormalizedResultDispatchSet {
    pub fn terms(&self) -> &[NormalizedDomainTerm] {
        &self.terms
    }

    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    pub fn identity(&self) -> String {
        self.terms
            .iter()
            .map(|term| match term {
                NormalizedDomainTerm::Arithmetic(name) => format!("arithmetic:{name}"),
                NormalizedDomainTerm::Compiler(identity) => format!("compiler:{identity}"),
                NormalizedDomainTerm::Declared(name) => format!("declared:{name}"),
            })
            .collect::<Vec<_>>()
            .join("&")
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum NormalizedDomainTerm {
    Arithmetic(String),
    Compiler(String),
    Declared(String),
}
