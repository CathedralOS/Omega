use crate::source_state::{data, types};
use crate::storage::declaration_tables_and_index::flat_handle_index::FlatKeyMap;
use arena::HandleSpan;

#[macro_export]
macro_rules! digest_commitment {
($(#[$attr:meta])* $name:ident) => {
    $(#[$attr])*
    #[derive(record_storage::Record)]
    pub struct $name([u8; 32]);

    impl $name {
        pub const fn from_digest(digest: [u8; 32]) -> Self {
            Self(digest)
        }

        pub const fn as_bytes(self) -> [u8; 32] {
            self.0
        }

        pub fn is_zero(self) -> bool {
            self.0 == [0; 32]
        }
    }
};
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct MachineSpecialization {
    pub template: symbols::SymbolHandle,
    pub template_parameters: HandleSpan<data::TypeParameter>,
    pub binding_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub instance: symbols::SymbolHandle,
    pub states: HandleSpan<CapturedMachineState>,
    pub conformance_arguments: Vec<symbols::SymbolHandle>,
    pub conformance_applications: Vec<ClosedConformanceApplication>,
    pub operand_region_formals: Vec<crate::source_state::type_identity::LifetimeParameterIdentity>,
}

#[derive(Debug, Clone, Default, record_storage::Record)]
pub struct ClosedConformanceApplication {
    pub declaration: symbols::SymbolHandle,
    pub trait_scope: crate::source_state::trait_definition::RetainedTraitScope,
    pub callable_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub arguments: Box<[crate::source_state::expression::StaticMachineArgument]>,
    pub lifetime_arguments: Vec<String>,
    pub type_arguments: Vec<String>,
    pub const_arguments: Vec<ClosedConformanceConstArgument>,
    pub machine_arguments: Vec<symbols::SymbolHandle>,
    pub trait_definition: symbols::SymbolHandle,
    pub trait_lifetime_arguments: Vec<String>,
    pub trait_arguments: Vec<String>,
    pub rows: Vec<ClosedConformanceRowIdentity>,
    pub report_fingerprint: u64,
    pub commitment: ClosedConformanceApplicationCommitment,
    pub identity_encoding: std::sync::Arc<[u8]>,
}

impl ClosedConformanceApplication {
    pub(crate) fn seal_encoding(&mut self, encoding: String) {
        let mut fingerprint = wire::fnv1a::Fnv1a::new();
        fingerprint.string_framed(&encoding);
        let mut digest = wire::crypto::blake3::Hasher::new();
        digest.update(b"OMEGA-TYPED-CONFORMANCE-APPLICATION\0");
        digest.update(encoding.as_bytes());
        self.report_fingerprint = fingerprint.finish();
        self.commitment =
            ClosedConformanceApplicationCommitment::from_digest(digest.finalize().into());
        self.identity_encoding = std::sync::Arc::from(encoding.into_bytes());
    }

    pub(crate) fn same_selection_metadata(&self, other: &Self) -> bool {
        self.report_fingerprint == other.report_fingerprint
            && self.declaration == other.declaration
            && self.trait_definition == other.trait_definition
            && self.commitment == other.commitment
            && self.identity_encoding == other.identity_encoding
            && self.lifetime_arguments == other.lifetime_arguments
            && self.type_arguments == other.type_arguments
            && self.const_arguments == other.const_arguments
            && self.machine_arguments == other.machine_arguments
            && self.trait_lifetime_arguments == other.trait_lifetime_arguments
            && self.trait_arguments == other.trait_arguments
            && self.rows == other.rows
    }
}

impl PartialEq for ClosedConformanceApplication {
    fn eq(&self, other: &Self) -> bool {
        self.report_fingerprint == other.report_fingerprint
            && self.arguments.len() == other.arguments.len()
            && self.same_selection_metadata(other)
            && self.arguments == other.arguments
    }
}

impl Eq for ClosedConformanceApplication {}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum ClosedConformanceConstArgument {
    Evaluated {
        parameter_carrier: types::TypeReferenceHandle,
        declared_carrier: types::TypeReferenceHandle,
        value: application_identity::const_value::CanonicalConstIdentity,
    },
    CallerExpression {
        parameter_carrier: types::TypeReferenceHandle,
        expression: types::TypeReferenceHandle,
    },
    CallerBinder {
        parameter_carrier: types::TypeReferenceHandle,
        binder: symbols::SymbolHandle,
        binder_carrier: types::TypeReferenceHandle,
    },
}

digest_commitment! {
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
    ClosedConformanceApplicationCommitment
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct ClosedConformanceRowIdentity {
    pub declaring_trait: symbols::SymbolHandle,
    pub requirement: symbols::SymbolHandle,
    pub realization_machine: symbols::SymbolHandle,
    pub realization_state: symbols::SymbolHandle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClosedConformanceApplicationSite {
    Invocation {
        specialization: usize,
        application: usize,
    },
    Occurrence(crate::source_state::static_applications::StaticMachineApplicationHandle),
    TraitArgument(arena::Handle<TraitImplementationApplication>),
    ProductOperand(arena::Handle<crate::source_state::product_operand::ProductOperandApplication>),
    DataArgument(arena::Handle<DataImplementationApplication>),
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct TraitImplementationApplication {
    pub source_scope: crate::source_state::trait_definition::RetainedTraitScope,
    pub parameter: symbols::SymbolHandle,
    pub argument: types::TypeReferenceHandle,
    pub supplying_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub application: ClosedConformanceApplication,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct DataImplementationApplication {
    pub source_application: types::TypeReferenceHandle,
    pub lexical_owner: symbols::SymbolHandle,
    pub parameter: symbols::SymbolHandle,
    pub argument: types::TypeReferenceHandle,
    pub supplying_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    pub application: ClosedConformanceApplication,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct CapturedMachineApplication {
    /// All demanded owned members and their lexical declarations at this map tuple.
    pub declarations: Vec<CapturedMachineDeclaration>,
    pub supplying_application:
        crate::source_state::static_applications::StaticMachineApplicationHandle,
    /// The exact lexical call when the map was supplied by an expression.
    pub supplying_call: crate::source_state::expression::ExpressionHandle,
    pub conformance_application: ClosedConformanceApplication,
    /// A demanded member with its own static parameters
    /// (`forward<const Count: u64>`) closed at one call's own arguments.
    pub closed_members: Vec<CapturedMemberClosure>,
}

/// The machine stage 04 generated from a captured member copy for the own
/// static arguments of one named call (`Selected::<3u64>::forward::<17u64>`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct CapturedMemberClosure {
    /// The named call's authored application, which keeps its own arguments.
    pub application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    /// The application that closed the copy; it binds the copy's own
    /// parameters to the call's arguments.
    pub closing: crate::source_state::static_applications::StaticMachineApplicationHandle,
    /// The copied member the arguments close.
    pub instance: symbols::SymbolHandle,
    /// The generated machine for those arguments.
    pub closed: symbols::SymbolHandle,
}

impl CapturedMachineApplication {
    /// The closed copy for a named call's own static arguments, if stage 04
    /// generated one for this member.
    pub fn closed_member(
        &self,
        application: crate::source_state::static_applications::StaticMachineApplicationHandle,
        instance: symbols::SymbolHandle,
    ) -> Option<symbols::SymbolHandle> {
        self.closed_members
            .iter()
            .find(|closure| closure.application == application && closure.instance == instance)
            .map(|closure| closure.closed)
    }

    pub fn binding_application(
        &self,
    ) -> crate::source_state::static_applications::StaticMachineApplicationHandle {
        self.conformance_application.callable_application
    }

    pub fn declaration(
        &self,
        template: symbols::SymbolHandle,
    ) -> Result<Option<&CapturedMachineDeclaration>, &'static str> {
        let mut matching = self
            .declarations
            .iter()
            .filter(|body| body.template == template);
        let result = matching.next();
        if matching.next().is_some() {
            return Err("map application repeats a captured declaration");
        }
        Ok(result)
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct CapturedMachineDeclaration {
    pub template: symbols::SymbolHandle,
    pub instance: symbols::SymbolHandle,
    pub normalized_template_identity: String,
    pub states: HandleSpan<CapturedMachineState>,
    pub parameters: Vec<(symbols::SymbolHandle, symbols::SymbolHandle)>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct CapturedMachineState {
    pub template: symbols::SymbolHandle,
    pub instance: symbols::SymbolHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct StaticRequirementDispatch {
    pub evidence_parameter: symbols::SymbolHandle,
    pub declaring_trait: symbols::SymbolHandle,
    pub requirement: symbols::SymbolHandle,
    pub realization_machine: symbols::SymbolHandle,
    pub realization_state: symbols::SymbolHandle,
}

type CapturedDeclarationRef = (arena::Handle<CapturedMachineApplication>, u32);

#[derive(Clone)]
enum CapturedEntryBucket {
    Single(CapturedDeclarationRef),
    // Boxed so the dominant single-entry bucket stays compact inline.
    #[allow(clippy::box_collection)]
    Multiple(Box<Vec<CapturedDeclarationRef>>),
}

impl CapturedEntryBucket {
    fn as_slice(&self) -> &[CapturedDeclarationRef] {
        match self {
            Self::Single(entry) => std::slice::from_ref(entry),
            Self::Multiple(entries) => entries.as_slice(),
        }
    }

    fn insert_ordered(&mut self, entry: CapturedDeclarationRef) {
        match self {
            Self::Single(existing) => {
                if *existing == entry {
                    return;
                }
                let existing_key = (existing.0.arena_index(), existing.1);
                let new_key = (entry.0.arena_index(), entry.1);
                let entries = if existing_key < new_key {
                    vec![*existing, entry]
                } else {
                    vec![entry, *existing]
                };
                *self = Self::Multiple(Box::new(entries));
            }
            Self::Multiple(entries) => insert_captured_entry_ordered(entries, entry),
        }
    }

    fn remove_application(&mut self, handle: arena::Handle<CapturedMachineApplication>) -> bool {
        match self {
            Self::Single((existing_handle, _)) => *existing_handle == handle,
            Self::Multiple(entries) => {
                entries.retain(|&(existing_handle, _)| existing_handle != handle);
                match entries.len() {
                    0 => true,
                    1 => {
                        let remaining = entries[0];
                        *self = Self::Single(remaining);
                        false
                    }
                    _ => false,
                }
            }
        }
    }
}

#[derive(Clone, Default)]
pub struct CapturedMachineApplicationTable {
    arena: arena::RootedArena<CapturedMachineApplication>,
    by_instance: Option<std::sync::Arc<FlatKeyMap<symbols::SymbolHandle, CapturedEntryBucket>>>,
}

impl PartialEq for CapturedMachineApplicationTable {
    fn eq(&self, other: &Self) -> bool {
        self.arena == other.arena
    }
}

impl Eq for CapturedMachineApplicationTable {}

impl std::fmt::Debug for CapturedMachineApplicationTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.arena, formatter)
    }
}

impl std::ops::Deref for CapturedMachineApplicationTable {
    type Target = arena::RootedArena<CapturedMachineApplication>;

    fn deref(&self) -> &Self::Target {
        &self.arena
    }
}

impl record_storage::Record for CapturedMachineApplicationTable {
    fn write(
        &self,
        writer: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        self.arena.write(writer)
    }

    fn read<Context>(
        reader: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let arena = arena::RootedArena::<CapturedMachineApplication>::read(reader)?;
        Ok(Self::from_rooted_arena(arena))
    }
}

impl From<arena::Arena<CapturedMachineApplication>> for CapturedMachineApplicationTable {
    fn from(arena: arena::Arena<CapturedMachineApplication>) -> Self {
        Self::from_rooted_arena(arena.into())
    }
}

impl From<arena::RootedArena<CapturedMachineApplication>> for CapturedMachineApplicationTable {
    fn from(arena: arena::RootedArena<CapturedMachineApplication>) -> Self {
        Self::from_rooted_arena(arena)
    }
}

/// Mutable handle guard for a row in [`CapturedMachineApplicationTable`].
/// Reindexes `by_instance` on drop only if the declaration instances changed.
pub struct CapturedMachineApplicationMut<'a> {
    table: &'a mut CapturedMachineApplicationTable,
    handle: arena::Handle<CapturedMachineApplication>,
    old_instances: Vec<symbols::SymbolHandle>,
}

impl std::ops::Deref for CapturedMachineApplicationMut<'_> {
    type Target = CapturedMachineApplication;

    fn deref(&self) -> &Self::Target {
        self.table.arena.get(self.handle)
    }
}

impl std::ops::DerefMut for CapturedMachineApplicationMut<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.table.arena.get_mut(self.handle)
    }
}

impl Drop for CapturedMachineApplicationMut<'_> {
    fn drop(&mut self) {
        let changed = {
            let declarations = &self.table.arena.get(self.handle).declarations;
            declarations.len() != self.old_instances.len()
                || declarations
                    .iter()
                    .zip(&self.old_instances)
                    .any(|(decl, &old)| decl.instance != old)
        };
        if changed {
            self.table
                .reindex_declarations(self.handle, &self.old_instances);
        }
    }
}

impl CapturedMachineApplicationTable {
    pub fn from_rooted_arena(arena: arena::RootedArena<CapturedMachineApplication>) -> Self {
        let mut by_instance: FlatKeyMap<symbols::SymbolHandle, CapturedEntryBucket> =
            FlatKeyMap::new();
        for (handle, application) in arena.iter() {
            for (position, declaration) in application.declarations.iter().enumerate() {
                insert_captured_into_map(
                    &mut by_instance,
                    declaration.instance,
                    (handle, position as u32),
                );
            }
        }
        Self {
            arena,
            by_instance: (!by_instance.is_empty()).then(|| std::sync::Arc::new(by_instance)),
        }
    }

    pub fn declarations_for_instance(
        &self,
        instance: symbols::SymbolHandle,
    ) -> &[(arena::Handle<CapturedMachineApplication>, u32)] {
        if !instance.is_valid() {
            return &[];
        }
        self.by_instance
            .as_ref()
            .and_then(|map| map.get(&instance))
            .map(CapturedEntryBucket::as_slice)
            .unwrap_or(&[])
    }

    pub fn insert(
        &mut self,
        application: CapturedMachineApplication,
    ) -> arena::Handle<CapturedMachineApplication> {
        let handle = self.arena.insert(application);
        if !self.arena.get(handle).declarations.is_empty() {
            let map = std::sync::Arc::make_mut(
                self.by_instance
                    .get_or_insert_with(|| std::sync::Arc::new(FlatKeyMap::new())),
            );
            for (position, declaration) in self.arena.get(handle).declarations.iter().enumerate() {
                insert_captured_into_map(map, declaration.instance, (handle, position as u32));
            }
        }
        handle
    }

    pub fn get_mut(
        &mut self,
        handle: arena::Handle<CapturedMachineApplication>,
    ) -> CapturedMachineApplicationMut<'_> {
        let old_instances = self
            .arena
            .get(handle)
            .declarations
            .iter()
            .map(|decl| decl.instance)
            .collect();
        CapturedMachineApplicationMut {
            table: self,
            handle,
            old_instances,
        }
    }

    pub fn free(&mut self, handle: arena::Handle<CapturedMachineApplication>) -> bool {
        if !self.arena.is_valid(handle) {
            return false;
        }
        let old_instances: Vec<_> = self
            .arena
            .get(handle)
            .declarations
            .iter()
            .map(|decl| decl.instance)
            .collect();
        let freed = self.arena.free(handle);
        if freed
            && !old_instances.is_empty()
            && let Some(arc) = self.by_instance.as_mut()
        {
            let map = std::sync::Arc::make_mut(arc);
            for instance in old_instances {
                remove_captured_from_map(map, &instance, handle);
            }
            if map.is_empty() {
                self.by_instance = None;
            }
        }
        freed
    }

    fn reindex_declarations(
        &mut self,
        handle: arena::Handle<CapturedMachineApplication>,
        old_instances: &[symbols::SymbolHandle],
    ) {
        if !old_instances.is_empty()
            && let Some(arc) = self.by_instance.as_mut()
        {
            let map = std::sync::Arc::make_mut(arc);
            for &instance in old_instances {
                remove_captured_from_map(map, &instance, handle);
            }
            if map.is_empty() {
                self.by_instance = None;
            }
        }
        if !self.arena.get(handle).declarations.is_empty() {
            let map = std::sync::Arc::make_mut(
                self.by_instance
                    .get_or_insert_with(|| std::sync::Arc::new(FlatKeyMap::new())),
            );
            for (position, declaration) in self.arena.get(handle).declarations.iter().enumerate() {
                insert_captured_into_map(map, declaration.instance, (handle, position as u32));
            }
        }
    }
}

fn insert_captured_into_map(
    map: &mut FlatKeyMap<symbols::SymbolHandle, CapturedEntryBucket>,
    instance: symbols::SymbolHandle,
    entry: CapturedDeclarationRef,
) {
    if let Some(bucket) = map.get_mut(&instance) {
        bucket.insert_ordered(entry);
    } else {
        map.insert(instance, CapturedEntryBucket::Single(entry));
    }
}

fn remove_captured_from_map(
    map: &mut FlatKeyMap<symbols::SymbolHandle, CapturedEntryBucket>,
    instance: &symbols::SymbolHandle,
    handle: arena::Handle<CapturedMachineApplication>,
) {
    let should_remove = map
        .get_mut(instance)
        .is_some_and(|bucket| bucket.remove_application(handle));
    if should_remove {
        map.remove(instance);
    }
}

fn insert_captured_entry_ordered(
    rows: &mut Vec<(arena::Handle<CapturedMachineApplication>, u32)>,
    entry: (arena::Handle<CapturedMachineApplication>, u32),
) {
    let key = (entry.0.arena_index(), entry.1);
    match rows.last() {
        None => rows.push(entry),
        Some(last) if (last.0.arena_index(), last.1) < key => rows.push(entry),
        Some(_) => {
            let pos = rows.partition_point(|existing| (existing.0.arena_index(), existing.1) < key);
            if rows.get(pos) != Some(&entry) {
                rows.insert(pos, entry);
            }
        }
    }
}
