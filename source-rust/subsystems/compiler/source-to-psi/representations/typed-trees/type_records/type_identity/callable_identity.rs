use super::constraint_identity::{atom, compound};
use super::coordinates::CoordinateTag;
use super::{NormalizedResultDispatchSet, TypeIdentityId};
use crate::source_state::TypedTrees;
use crate::source_state::machine::Machine;
use crate::source_state::operator::OperatorDefinition;
use crate::source_state::signature::StateSignature;
use crate::source_state::trait_definition::TraitDefinition;

#[derive(
    Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct CallableIdentityId(u32);

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, record_storage::Record)]
pub struct CallablePathId(u32);

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, record_storage::Record)]
pub struct CallableParametersId(u32);

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, record_storage::Record)]
pub struct CallableResultDispatchId(u32);

// Callable paths are interned only so identities compare by path; no
// reader looks a path back up by slot, so that handle omits `slot`.
macro_rules! interned_handle {
    ($name:ident) => {
        impl $name {
            pub fn is_valid(self) -> bool {
                self.0 != 0
            }

            fn from_slot(slot: usize) -> Self {
                Self(slot as u32 + 1)
            }
        }
    };
    ($name:ident, readable) => {
        interned_handle!($name);

        impl $name {
            fn slot(self) -> Option<usize> {
                (self.0 != 0).then(|| self.0 as usize - 1)
            }
        }
    };
}

interned_handle!(CallableIdentityId, readable);
interned_handle!(CallablePathId);
interned_handle!(CallableParametersId, readable);
interned_handle!(CallableResultDispatchId, readable);

pub(crate) struct CallableIdentityParts {
    pub(crate) path: String,
    pub(crate) parameters: String,
    pub(crate) result_dispatch: NormalizedResultDispatchSet,
}

struct BoundaryOperatorIdentityParts {
    path: String,
    parameter_types: Vec<TypeIdentityId>,
    result_type: TypeIdentityId,
    parameters: String,
    result_dispatch: NormalizedResultDispatchSet,
    text: String,
}

// These values are immutable interner keys or derived lookup directories.
// A fork owns its directory writes, while old text/dispatch keys retain
// their payload when the directory gains a genuinely new identity.
#[derive(Debug, PartialEq, Eq, Hash)]
struct SharedValue<T>(std::sync::Arc<T>);

impl<T> Clone for SharedValue<T> {
    fn clone(&self) -> Self {
        Self(std::sync::Arc::clone(&self.0))
    }
}
impl<T> From<T> for SharedValue<T> {
    fn from(value: T) -> Self {
        Self(std::sync::Arc::new(value))
    }
}
impl<T: Default> Default for SharedValue<T> {
    fn default() -> Self {
        T::default().into()
    }
}
impl<T> std::ops::Deref for SharedValue<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.0
    }
}
impl<T: Clone> std::ops::DerefMut for SharedValue<T> {
    fn deref_mut(&mut self) -> &mut T {
        std::sync::Arc::make_mut(&mut self.0)
    }
}
impl<T> std::borrow::Borrow<T> for SharedValue<T> {
    fn borrow(&self) -> &T {
        self
    }
}
impl std::borrow::Borrow<str> for SharedValue<Box<str>> {
    fn borrow(&self) -> &str {
        self
    }
}
impl<T: record_storage::Record> record_storage::Record for SharedValue<T> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        // Preserve the old key/directory bytes; sharing is local ownership,
        // not an additional persisted identity or numbering authority.
        T::write(self, output)
    }
    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        let owner = record_storage::shared_allocation_bytes(std::alloc::Layout::new::<T>())
            .ok_or_else(|| input.error("callable identity owner allocation overflow"))?;
        input.allocate(owner)?;
        Ok(T::read(input)?.into())
    }
}

const EMPTY_SLOT: u32 = u32::MAX;
const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

#[inline]
fn mix_u32(hash: u64, value: u32) -> u64 {
    (hash ^ u64::from(value)).wrapping_mul(FNV_PRIME)
}

#[inline]
fn mix_bytes(mut hash: u64, bytes: &[u8]) -> u64 {
    for &byte in bytes {
        hash = (hash ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
    }
    hash
}

#[inline]
fn hash_str(text: &str) -> u64 {
    let hash = mix_u32(FNV_OFFSET_BASIS, text.len() as u32);
    mix_bytes(hash, text.as_bytes())
}

fn hash_result_dispatch(dispatch: &NormalizedResultDispatchSet) -> u64 {
    let mut hash = mix_u32(FNV_OFFSET_BASIS, dispatch.terms().len() as u32);
    for term in dispatch.terms() {
        let (tag, text) = match term {
            super::NormalizedDomainTerm::Arithmetic(text) => (1u32, text.as_str()),
            super::NormalizedDomainTerm::Compiler(text) => (2u32, text.as_str()),
            super::NormalizedDomainTerm::Declared(text) => (3u32, text.as_str()),
        };
        hash = mix_u32(hash, tag);
        hash = mix_u32(hash, text.len() as u32);
        hash = mix_bytes(hash, text.as_bytes());
    }
    hash
}

#[inline]
fn hash_record_key(
    path: CallablePathId,
    parameters: CallableParametersId,
    result_dispatch: CallableResultDispatchId,
) -> u64 {
    let hash = mix_u32(FNV_OFFSET_BASIS, path.0);
    let hash = mix_u32(hash, parameters.0);
    mix_u32(hash, result_dispatch.0)
}

fn hash_boundary_operator_key(
    path: CallablePathId,
    parameter_types: &[TypeIdentityId],
    result_type: TypeIdentityId,
) -> u64 {
    let mut hash = mix_u32(FNV_OFFSET_BASIS, path.0);
    hash = mix_u32(hash, parameter_types.len() as u32);
    for parameter in parameter_types {
        let raw = parameter
            .storage_index()
            .map_or(0, |index| index as u32 + 1);
        hash = mix_u32(hash, raw);
    }
    let result_raw = result_type
        .storage_index()
        .map_or(0, |index| index as u32 + 1);
    mix_u32(hash, result_raw)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
struct SlotBucket {
    hash: u64,
    slot: u32,
}

impl Default for SlotBucket {
    fn default() -> Self {
        Self {
            hash: 0,
            slot: EMPTY_SLOT,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
struct SlotIndex {
    buckets: Vec<SlotBucket>,
    len: u32,
}

impl SlotIndex {
    fn find(&self, hash: u64, mut matches: impl FnMut(usize) -> bool) -> Option<usize> {
        let cap = self.buckets.len();
        if cap == 0 || !cap.is_power_of_two() {
            return None;
        }
        let mask = cap - 1;
        let mut cursor = (hash as usize) & mask;
        for _ in 0..cap {
            let bucket = self.buckets[cursor];
            if bucket.slot == EMPTY_SLOT {
                return None;
            }
            if bucket.hash == hash && matches(bucket.slot as usize) {
                return Some(bucket.slot as usize);
            }
            cursor = (cursor + 1) & mask;
        }
        None
    }

    fn insert(&mut self, hash: u64, slot: usize) {
        if (self.len as usize + 1) * 10 > self.buckets.len() * 7 {
            let new_len = if self.buckets.is_empty() {
                16
            } else {
                self.buckets.len() * 2
            };
            let old = std::mem::replace(&mut self.buckets, vec![SlotBucket::default(); new_len]);
            let mask = new_len - 1;
            for bucket in old {
                if bucket.slot == EMPTY_SLOT {
                    continue;
                }
                let mut cursor = (bucket.hash as usize) & mask;
                while self.buckets[cursor].slot != EMPTY_SLOT {
                    cursor = (cursor + 1) & mask;
                }
                self.buckets[cursor] = bucket;
            }
        }
        let mask = self.buckets.len() - 1;
        let mut cursor = (hash as usize) & mask;
        while self.buckets[cursor].slot != EMPTY_SLOT {
            cursor = (cursor + 1) & mask;
        }
        self.buckets[cursor] = SlotBucket {
            hash,
            slot: slot as u32,
        };
        self.len += 1;
    }
}

#[derive(Clone, PartialEq, Eq, record_storage::Record)]
struct CallableIdentityRecord {
    path: CallablePathId,
    parameters: CallableParametersId,
    result_dispatch: CallableResultDispatchId,
    text: Box<str>,
}

#[derive(Clone, PartialEq, Eq, record_storage::Record)]
struct BoundaryOperatorRecord {
    path: CallablePathId,
    parameter_types: Vec<TypeIdentityId>,
    result_type: TypeIdentityId,
    identity: CallableIdentityId,
}

#[derive(Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct CallableIdentityTable {
    paths: arena::RetainedRows<Box<str>>,
    path_slots: SharedValue<SlotIndex>,
    parameters: arena::RetainedRows<Box<str>>,
    parameter_slots: SharedValue<SlotIndex>,
    result_dispatches: arena::RetainedRows<NormalizedResultDispatchSet>,
    result_dispatch_slots: SharedValue<SlotIndex>,
    records: arena::RetainedRows<CallableIdentityRecord>,
    record_slots: SharedValue<SlotIndex>,
    boundary_operators: arena::RetainedRows<BoundaryOperatorRecord>,
    boundary_operator_slots: SharedValue<SlotIndex>,
}

fn intern_boxed_text<I: Copy>(
    text: &str,
    texts: &mut arena::RetainedRows<Box<str>>,
    slots: &mut SharedValue<SlotIndex>,
    mint: impl Fn(usize) -> I,
) -> I {
    let hash = hash_str(text);
    if let Some(slot) = slots.find(hash, |slot| {
        texts.get(slot).is_some_and(|existing| &**existing == text)
    }) {
        return mint(slot);
    }
    let slot = texts.len();
    let interned = mint(slot);
    texts.push(text.into());
    slots.insert(hash, slot);
    interned
}

impl CallableIdentityTable {
    #[cfg(test)]
    fn lookup_path(&self, path: &str) -> Option<CallablePathId> {
        let hash = hash_str(path);
        self.path_slots
            .find(hash, |slot| {
                self.paths
                    .get(slot)
                    .is_some_and(|existing| &**existing == path)
            })
            .map(CallablePathId::from_slot)
    }

    fn intern_path(&mut self, path: &str) -> CallablePathId {
        intern_boxed_text(
            path,
            &mut self.paths,
            &mut self.path_slots,
            CallablePathId::from_slot,
        )
    }

    fn intern_parameters(&mut self, parameters: &str) -> CallableParametersId {
        intern_boxed_text(
            parameters,
            &mut self.parameters,
            &mut self.parameter_slots,
            CallableParametersId::from_slot,
        )
    }

    fn intern_result_dispatch(
        &mut self,
        result_dispatch: NormalizedResultDispatchSet,
    ) -> CallableResultDispatchId {
        let hash = hash_result_dispatch(&result_dispatch);
        if let Some(slot) = self.result_dispatch_slots.find(hash, |slot| {
            self.result_dispatches
                .get(slot)
                .is_some_and(|existing| existing == &result_dispatch)
        }) {
            return CallableResultDispatchId::from_slot(slot);
        }
        let slot = self.result_dispatches.len();
        self.result_dispatches.push(result_dispatch);
        self.result_dispatch_slots.insert(hash, slot);
        CallableResultDispatchId::from_slot(slot)
    }

    fn intern(&mut self, parts: CallableIdentityParts) -> CallableIdentityId {
        let path = self.intern_path(&parts.path);
        let parameters = self.intern_parameters(&parts.parameters);
        let result_dispatch = self.intern_result_dispatch(parts.result_dispatch);
        let hash = hash_record_key(path, parameters, result_dispatch);
        if let Some(slot) = self.record_slots.find(hash, |slot| {
            self.records.get(slot).is_some_and(|record| {
                record.path == path
                    && record.parameters == parameters
                    && record.result_dispatch == result_dispatch
            })
        }) {
            return CallableIdentityId::from_slot(slot);
        }
        let dispatch_text = result_dispatch
            .slot()
            .and_then(|index| self.result_dispatches.get(index))
            .map(NormalizedResultDispatchSet::identity)
            .unwrap_or_default();
        let text: Box<str> = compound(
            CoordinateTag::NamedCallable,
            [
                atom(CoordinateTag::Path, &parts.path),
                atom(CoordinateTag::Parameters, &parts.parameters),
                atom(CoordinateTag::ResultDispatch, &dispatch_text),
            ],
        )
        .into();
        let slot = self.records.len();
        let interned = CallableIdentityId::from_slot(slot);
        self.records.push(CallableIdentityRecord {
            path,
            parameters,
            result_dispatch,
            text,
        });
        self.record_slots.insert(hash, slot);
        interned
    }

    fn intern_boundary_operator(
        &mut self,
        parts: BoundaryOperatorIdentityParts,
    ) -> CallableIdentityId {
        let path = self.intern_path(&parts.path);
        let hash = hash_boundary_operator_key(path, &parts.parameter_types, parts.result_type);
        if let Some(slot) = self.boundary_operator_slots.find(hash, |slot| {
            self.boundary_operators.get(slot).is_some_and(|entry| {
                entry.path == path
                    && entry.result_type == parts.result_type
                    && entry.parameter_types == parts.parameter_types
            })
        }) {
            return self.boundary_operators[slot].identity;
        }
        let parameters = self.intern_parameters(&parts.parameters);
        let result_dispatch = self.intern_result_dispatch(parts.result_dispatch);
        let identity = CallableIdentityId::from_slot(self.records.len());
        let text: Box<str> = parts.text.into();
        self.records.push(CallableIdentityRecord {
            path,
            parameters,
            result_dispatch,
            text,
        });
        let entry_slot = self.boundary_operators.len();
        self.boundary_operators.push(BoundaryOperatorRecord {
            path,
            parameter_types: parts.parameter_types,
            result_type: parts.result_type,
            identity,
        });
        self.boundary_operator_slots.insert(hash, entry_slot);
        identity
    }

    fn record(&self, identity: CallableIdentityId) -> Option<&CallableIdentityRecord> {
        self.records.get(identity.slot()?)
    }
}

#[cfg(test)]
mod ownership_tests {
    use super::*;

    #[test]
    fn shared_callable_key_preserves_bytes_and_charges_its_owner() {
        let original: Box<str> = "callable".into();
        let shared: SharedValue<_> = original.clone().into();
        let limits = record_storage::RecordLimits::default();
        let bytes = record_storage::encode(&original, limits).unwrap();
        assert_eq!(record_storage::encode(&shared, limits).unwrap(), bytes);
        let decoded: SharedValue<Box<str>> = record_storage::decode(&bytes, limits).unwrap();
        assert_eq!(*decoded, original);
        let tight = record_storage::RecordLimits {
            allocation: original.len(),
            ..limits
        };
        assert!(record_storage::decode::<Box<str>>(&bytes, tight).is_ok());
        assert!(record_storage::decode::<SharedValue<Box<str>>>(&bytes, tight).is_err());
    }

    #[test]
    fn callable_fork_retains_side_payloads_until_a_new_identity_is_inserted() {
        let parts = |name: &str| CallableIdentityParts {
            path: name.into(),
            parameters: "parameters".into(),
            result_dispatch: NormalizedResultDispatchSet::default(),
        };
        let original = arena::OwnedInterner::<CallableIdentityTable>::default();
        let first = original.with_mut(|table| table.intern(parts("first")));
        let fork = original.clone();
        let retained = original.with(|table| &table.records[0] as *const _);
        assert_eq!(fork.with(|table| &table.records[0] as *const _), retained);
        assert_eq!(fork.with_mut(|table| table.intern(parts("first"))), first);
        assert_eq!(fork.with(|table| &table.records[0] as *const _), retained);

        let second = fork.with_mut(|table| table.intern(parts("second")));
        assert_ne!(first, second);
        assert_eq!(original.with(|table| table.records.len()), 1);
        assert_eq!(fork.with(|table| table.records.len()), 2);
        assert_eq!(fork.with(|table| &table.records[0] as *const _), retained);
        assert_eq!(
            original.with(|table| &table.paths[0] as *const _),
            fork.with(|table| &table.paths[0] as *const _)
        );
        assert!(original.with(|table| table.lookup_path("second").is_none()));
        assert!(original.with(|table| table.record(second).is_none()));
        assert_eq!(
            original.with(|table| table.record(first).unwrap().text.clone()),
            fork.with(|table| table.record(first).unwrap().text.clone())
        );
    }

    #[test]
    fn flat_slot_index_grows_deduplicates_and_roundtrips_record_storage() {
        let mut table = CallableIdentityTable::default();
        let mut ids = Vec::new();
        for index in 0..40usize {
            let id = table.intern(CallableIdentityParts {
                path: format!("pkg::m_{index}"),
                parameters: format!("(x{}: u64)", index % 5),
                result_dispatch: NormalizedResultDispatchSet {
                    terms: vec![super::super::NormalizedDomainTerm::Declared(format!(
                        "Dom{}",
                        index % 3
                    ))],
                },
            });
            ids.push(id);
        }
        assert_eq!(table.records.len(), 40);
        assert_eq!(table.parameters.len(), 5);
        assert_eq!(table.result_dispatches.len(), 3);
        for (index, &expected) in ids.iter().enumerate() {
            let again = table.intern(CallableIdentityParts {
                path: format!("pkg::m_{index}"),
                parameters: format!("(x{}: u64)", index % 5),
                result_dispatch: NormalizedResultDispatchSet {
                    terms: vec![super::super::NormalizedDomainTerm::Declared(format!(
                        "Dom{}",
                        index % 3
                    ))],
                },
            });
            assert_eq!(again, expected);
        }
        let limits = record_storage::RecordLimits::default();
        let encoded = record_storage::encode(&table, limits).unwrap();
        let mut decoded: CallableIdentityTable = record_storage::decode(&encoded, limits).unwrap();
        assert!(decoded == table);
        assert_eq!(
            decoded.intern(CallableIdentityParts {
                path: "pkg::m_17".into(),
                parameters: "(x2: u64)".into(),
                result_dispatch: NormalizedResultDispatchSet {
                    terms: vec![super::super::NormalizedDomainTerm::Declared("Dom2".into())],
                },
            }),
            ids[17]
        );
    }
}

impl TypedTrees {
    /// Derives from the supplied signature, then reuses the canonical record.
    /// Callers may supply temporary declarations that are not owned by these
    /// trees, so neither their address nor a tree revision identifies their contents.
    pub fn machine_callable_identity(&self, machine: &Machine) -> CallableIdentityId {
        let parts = self.machine_callable_identity_parts(machine);
        self.intern_callable_identity(parts)
    }

    pub fn trait_requirement_callable_identity(
        &self,
        trait_definition: &TraitDefinition,
        requirement: &StateSignature,
    ) -> CallableIdentityId {
        let parts = self.trait_requirement_callable_identity_parts(trait_definition, requirement);
        self.intern_callable_identity(Some(parts))
    }

    /// Keep the declaration's own parameter categories with its signature.
    /// The receiving artifact checks this definition against each emitted
    /// method tuple; describing it establishes no conformance or proof.
    pub fn requirement_schema_definition(
        &self,
        owner: &TraitDefinition,
        requirement: &StateSignature,
    ) -> Result<(Vec<u8>, Vec<u8>), &'static str> {
        use crate::source_state::data::TypeParameterKind;
        let parameters = self.state_signature_type_parameters(requirement);
        if parameters.is_empty() != requirement.type_parameters.is_empty() {
            return Err("requirement schema has an invalid parameter span");
        }
        let signature = self.trait_requirement_callable_identity_text(owner, requirement);
        if signature.is_empty() {
            return Err("requirement schema has no exact original signature");
        }
        let mut bytes = b"omega.requirement-schema.v5\0".to_vec();
        let length = |bytes: &mut Vec<u8>, value: usize| -> Result<(), &'static str> {
            bytes.extend(
                u64::try_from(value)
                    .map_err(|_| "requirement schema length overflows")?
                    .to_le_bytes(),
            );
            Ok(())
        };
        length(&mut bytes, signature.len())?;
        bytes.extend(signature.as_bytes());
        length(&mut bytes, requirement.lifetime_parameters.len())?;
        length(&mut bytes, parameters.len())?;
        let mut kinds = Vec::with_capacity(parameters.len());
        let mut binders: Option<Vec<(symbols::SymbolHandle, String)>> = None;
        for parameter in parameters {
            let (kind, contract) = match &parameter.kind {
                TypeParameterKind::Type => (1, String::new()),
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    if !self
                        .type_reference_table
                        .contains_type_reference(*type_reference)
                    {
                        return Err("requirement schema has a stale parameter carrier");
                    }
                    let identity = self
                        .type_identity_text(self.package_qualified_type_identity(*type_reference))
                        .filter(|identity| !identity.is_empty())
                        .ok_or("requirement schema parameter has no declared carrier identity")?;
                    let kind = if matches!(parameter.kind, TypeParameterKind::Const { .. }) {
                        2
                    } else {
                        3
                    };
                    (kind, identity)
                }
                TypeParameterKind::Machine { contract } => {
                    use crate::source_state::type_identity::identity_context::{
                        TypeIdentityContext, TypeIdentityQualification,
                    };
                    let binders = binders.get_or_insert_with(|| {
                        let owner_parameters = self.trait_type_parameters(owner);
                        let mut list =
                            Vec::with_capacity(owner_parameters.len() + parameters.len());
                        for (ordinal, parameter) in
                            owner_parameters.iter().chain(parameters.iter()).enumerate()
                        {
                            list.push((parameter.symbol, format!("$T{ordinal}")));
                        }
                        list
                    });
                    let invalid = std::cell::Cell::new(false);
                    let context = TypeIdentityContext {
                        application_owner: requirement.symbol,
                        application_argument_owner: requirement.symbol,
                        invalid_application: Some(&invalid),
                        qualification: TypeIdentityQualification::PackageQualified,
                        binders,
                        ..Default::default()
                    };
                    let identity = crate::source_state::runtime_callable_identity::machine_contract(
                        self, contract, &context,
                    )
                    .map_err(|_| {
                        "requirement schema needs its complete higher-order parameter contract"
                    })?;
                    if invalid.get() || identity.is_empty() {
                        return Err(
                            "requirement schema needs its complete higher-order parameter contract",
                        );
                    }
                    (4, identity)
                }
                TypeParameterKind::Proof { .. }
                | TypeParameterKind::Implementation
                | TypeParameterKind::Proposition { .. } => {
                    return Err(
                        "requirement schema needs its complete higher-order parameter contract",
                    );
                }
            };
            kinds.push(kind);
            bytes.push(kind);
            bytes.push(match parameter.bounds.multiplicity {
                language_core::Multiplicity::Unrestricted => 1,
                language_core::Multiplicity::Affine => 2,
                language_core::Multiplicity::Linear => 3,
            });
            bytes.push(0);
            length(&mut bytes, contract.len())?;
            bytes.extend(contract.as_bytes());
        }
        // Callable identity uses result domains for overload selection;
        // it does not describe the result's reference or lifetime. Keep
        // the declaration's complete types here before that distinction
        // is erased, so a receiver can check the derived loan groups.
        let scope = crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(owner);
        let types = self.requirement_definition_types(&scope, requirement);
        bytes.push(u8::from(types.is_some()));
        if let Some((parameters, result, elided)) = types {
            length(&mut bytes, owner.lifetime_parameters.len())?;
            length(&mut bytes, elided)?;
            length(&mut bytes, parameters.len())?;
            for parameter in parameters {
                length(&mut bytes, parameter.len())?;
                bytes.extend(parameter.as_bytes());
            }
            length(&mut bytes, result.len())?;
            bytes.extend(result.as_bytes());
        }
        Ok((bytes, kinds))
    }

    /// Normalize a requirement's parameter and result types in one
    /// signature so every occurrence keeps its declared lifetime. The
    /// retained scope supplies the exact type and lifetime application.
    pub fn requirement_definition_types(
        &self,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
        requirement: &StateSignature,
    ) -> Option<(Vec<String>, String, usize)> {
        self.requirement_definition_types_with_sources(scope, requirement, &[], None, None)
    }

    pub(crate) fn requirement_definition_types_with_region_projection(
        &self,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
        requirement: &StateSignature,
        region_projection: Option<
            &dyn Fn(
                super::identity_context::SignatureRegion,
            ) -> super::identity_context::SignatureRegion,
        >,
    ) -> Option<(Vec<String>, String, usize)> {
        self.requirement_definition_types_with_sources(
            scope,
            requirement,
            &[],
            None,
            region_projection,
        )
    }

    pub fn exact_requirement_definition_types(
        &self,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
        requirement: &StateSignature,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Option<(Vec<String>, String, usize)> {
        let missing = std::cell::Cell::new(false);
        let result = self.requirement_definition_types_with_sources(
            scope,
            requirement,
            exact_sources,
            Some(&missing),
            None,
        );
        (!missing.get()).then_some(result).flatten()
    }

    fn requirement_definition_types_with_sources(
        &self,
        scope: &crate::source_state::trait_definition::AppliedTraitScope<'_>,
        requirement: &StateSignature,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
        missing_owner: Option<&std::cell::Cell<bool>>,
        region_projection: Option<
            &dyn Fn(
                super::identity_context::SignatureRegion,
            ) -> super::identity_context::SignatureRegion,
        >,
    ) -> Option<(Vec<String>, String, usize)> {
        let owner = scope.declaration;
        let owner_type_parameters = self.trait_type_parameters(owner);
        let requirement_type_parameters = self.state_signature_type_parameters(requirement);
        let mut type_parameters =
            Vec::with_capacity(owner_type_parameters.len() + requirement_type_parameters.len());
        type_parameters.extend(owner_type_parameters.iter().cloned());
        type_parameters.extend(requirement_type_parameters.iter().cloned());
        let requirement_lifetime_owner = self.lifetime_declaration_owner(requirement.symbol);
        let declared = super::declaration_lifetime_parameters(self, requirement_lifetime_owner)
            .map_or(requirement.lifetime_parameters.len(), <[_]>::len);
        let formals = self.executable_lifetime_parameters(requirement.symbol);
        let mut regions = Vec::with_capacity(formals.len().saturating_sub(declared));
        for formal in formals.iter().skip(declared) {
            regions.push((
                *formal,
                super::LifetimeParameterIdentity {
                    declaration: requirement_lifetime_owner,
                    ordinal: formal.ordinal,
                },
            ));
        }
        scope.with_identity_scopes(self, |application_scopes| {
            self.signature_types_in_context(
                super::identity_context::SignatureTypeIdentityContext {
                    binders: super::callable_type_binders(owner.symbol, (&type_parameters).into()),
                    signature: (requirement.symbol, requirement.symbol),
                    lifetime_owners: &[
                        (owner.symbol, owner.lifetime_parameters.len()),
                        (requirement_lifetime_owner, formals.len()),
                    ],
                    substitutions: &scope.substitutions,
                    region_projection,
                },
                self.state_signature_parameters(requirement),
                requirement.return_type,
                &super::identity_context::TypeIdentityContext {
                    substitutions: &scope.substitutions,
                    substitution_scope_starts: &scope.substitution_scope_starts,
                    application_scopes,
                    application_argument_owner: scope.argument_owner,
                    resolved_lifetimes: &regions,
                    exact_toolchain_sources: exact_sources,
                    missing_exact_nominal_owner: missing_owner,
                    ..Default::default()
                },
            )
        })
    }

    /// Keep a machine's declared lifetime relation in its published type
    /// identities. Overload identity deliberately omits this information;
    /// a checked declaration must retain the stronger source promise.
    pub fn machine_definition_types(&self, machine: &Machine) -> Option<(Vec<String>, String)> {
        let (parameters, result, _) =
            self.machine_definition_types_in(machine, Default::default())?;
        Some((parameters, result))
    }

    /// Package review needs the complete lifetime telescope and an exact
    /// source owner for every nominal in the published signature.
    pub fn exact_machine_definition_types(
        &self,
        machine: &Machine,
        exact_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Option<(Vec<String>, String, usize)> {
        let missing = std::cell::Cell::new(false);
        let result = self.machine_definition_types_in(
            machine,
            super::identity_context::TypeIdentityContext {
                exact_toolchain_sources: exact_sources,
                missing_exact_nominal_owner: Some(&missing),
                ..Default::default()
            },
        );
        (!missing.get()).then_some(result).flatten()
    }

    fn machine_definition_types_in(
        &self,
        machine: &Machine,
        application: super::identity_context::TypeIdentityContext<'_>,
    ) -> Option<(Vec<String>, String, usize)> {
        let [entry] = self.machine_states(machine).as_array()?;
        // Captured lifetimes keep their portable declaration owner. Only
        // this callable's own binders receive schema ordinals; otherwise
        // a captured region absent from the inputs could look universal.
        let lifetime_owner = self.lifetime_declaration_owner(machine.symbol);
        let declared = super::declaration_lifetime_parameters(self, lifetime_owner)?.len();
        let formals = self.executable_lifetime_parameters(machine.symbol);
        let extra_regions = if declared < formals.len() {
            let mut regions = Vec::with_capacity(
                application.resolved_lifetimes.len() + (formals.len() - declared),
            );
            regions.extend_from_slice(application.resolved_lifetimes);
            for formal in formals.iter().skip(declared) {
                regions.push((
                    *formal,
                    super::LifetimeParameterIdentity {
                        declaration: lifetime_owner,
                        ordinal: formal.ordinal,
                    },
                ));
            }
            Some(regions)
        } else {
            None
        };
        let resolved_lifetimes = extra_regions
            .as_deref()
            .unwrap_or(application.resolved_lifetimes);
        self.signature_definition_types(
            super::callable_type_binders(machine.symbol, self.machine_type_parameters(machine)),
            (machine.symbol, entry.symbol),
            &[(lifetime_owner, formals.len())],
            self.state_parameters(entry),
            entry.return_type,
            &super::identity_context::TypeIdentityContext {
                application_argument_owner: machine.symbol,
                resolved_lifetimes,
                ..application
            },
        )
    }

    fn signature_definition_types(
        &self,
        binders: Vec<(symbols::SymbolHandle, String)>,
        signature: (symbols::SymbolHandle, symbols::SymbolHandle),
        lifetime_owners: &[(symbols::SymbolHandle, usize)],
        parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
        result: crate::source_state::types::TypeReferenceHandle,
        application: &super::identity_context::TypeIdentityContext<'_>,
    ) -> Option<(Vec<String>, String, usize)> {
        self.signature_types_in_context(
            super::identity_context::SignatureTypeIdentityContext {
                binders,
                signature,
                lifetime_owners,
                substitutions: application.substitutions,
                region_projection: None,
            },
            parameters,
            result,
            application,
        )
    }

    pub(crate) fn signature_types(
        &self,
        scope: super::identity_context::SignatureTypeIdentityContext<'_>,
        parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
        result: crate::source_state::types::TypeReferenceHandle,
    ) -> Option<(Vec<String>, String, usize)> {
        let application = super::identity_context::TypeIdentityContext {
            substitutions: scope.substitutions,
            substitution_semantics: super::identity_context::SubstitutionSemantics::Simultaneous,
            require_owned_substitution_regions: true,
            application_argument_owner: scope.signature.0,
            ..Default::default()
        };
        self.signature_types_in_context(scope, parameters, result, &application)
    }

    fn signature_types_in_context(
        &self,
        scope: super::identity_context::SignatureTypeIdentityContext<'_>,
        parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
        result: crate::source_state::types::TypeReferenceHandle,
        application: &super::identity_context::TypeIdentityContext<'_>,
    ) -> Option<(Vec<String>, String, usize)> {
        use super::identity_context::{
            SignatureElision, TypeIdentityContext, TypeIdentityQualification,
            normalize_type_reference,
        };
        use std::cell::Cell;

        let super::identity_context::SignatureTypeIdentityContext {
            mut binders,
            signature,
            lifetime_owners,
            substitutions: _,
            region_projection,
        } = scope;
        binders.extend(
            parameters
                .iter()
                .enumerate()
                .map(|(ordinal, parameter)| (parameter.symbol, format!("$value{ordinal}"))),
        );
        let lifetimes = super::signature_lifetime_binders(self, lifetime_owners.iter().copied());
        let invalid = Cell::new(false);
        lifetime_owners.last()?;
        let elision = SignatureElision::inputs(lifetimes.len());
        let context = TypeIdentityContext {
            binders: &binders,
            lifetime_binders: &lifetimes,
            signature_region_projection: region_projection,
            signature_elision: Some(&elision),
            application_owner: signature.0,
            application_argument_owner: application.application_argument_owner,
            signature_owners: Some(signature),
            qualification: TypeIdentityQualification::PackageQualified,
            invalid_application: Some(&invalid),
            invalid_index_argument: Some(&invalid),
            encountered_elided_regions: Some(&invalid),
            ..*application
        };
        let declared_type = |reference| {
            self.contains_type_reference(reference)
                .then(|| normalize_type_reference(self, reference, &context))
        };
        let parameters = parameters
            .iter()
            .map(|parameter| declared_type(parameter.type_reference))
            .collect::<Option<Vec<_>>>()?;
        elision.enter_result();
        // An omitted result is the signature's Unit result, represented
        // by the zero handle. A nonzero stale handle remains unavailable.
        let result = if result.is_valid() {
            declared_type(result)?
        } else {
            normalize_type_reference(self, result, &context)
        };
        (!invalid.get()).then_some((parameters, result, elision.minted()))
    }

    #[cfg(test)]
    pub fn operator_callable_identity(&self, operator: &OperatorDefinition) -> CallableIdentityId {
        self.intern_callable_identity(self.operator_callable_identity_parts(operator))
    }

    pub fn boundary_operator_requirement_callable_identity(
        &self,
        operator: &OperatorDefinition,
    ) -> CallableIdentityId {
        if !operator.is_boundary {
            return Default::default();
        }
        if let Some(requirement) = self.machine(operator.symbol) {
            return self.machine_callable_identity(requirement);
        }
        let Some(parts) = self.boundary_operator_identity_parts(operator) else {
            return Default::default();
        };
        self.callable_identities
            .with_mut(|table| table.intern_boundary_operator(parts))
    }

    fn boundary_operator_identity_parts(
        &self,
        operator: &OperatorDefinition,
    ) -> Option<BoundaryOperatorIdentityParts> {
        let operator_parameters = self.operator_parameters(operator);
        let mut parameter_types = Vec::with_capacity(operator_parameters.len());
        let mut parameters = String::new();
        for (index, parameter) in operator_parameters.iter().enumerate() {
            let identity = self.normalized_type_identity(parameter.type_reference);
            let text = self.type_identity_text(identity)?;
            if index > 0 {
                parameters.push(',');
            }
            parameters.push_str(&text);
            parameter_types.push(identity);
        }
        let result_type = if operator.return_type.is_valid() {
            let identity = self.normalized_type_identity(operator.return_type);
            identity.is_valid().then_some(identity)?
        } else {
            Default::default()
        };
        Some(BoundaryOperatorIdentityParts {
            path: self.operator_path_string(operator.name),
            parameter_types,
            result_type,
            parameters,
            result_dispatch: self.normalized_result_dispatch_set(operator.return_type),
            text: crate::source_state::operator::boundary_operator_requirement_identity(
                self, operator,
            ),
        })
    }

    fn intern_callable_identity(&self, parts: Option<CallableIdentityParts>) -> CallableIdentityId {
        let Some(parts) = parts else {
            return CallableIdentityId::default();
        };
        self.callable_identities
            .with_mut(|table| table.intern(parts))
    }

    pub fn callable_identity_parameters(
        &self,
        identity: CallableIdentityId,
    ) -> CallableParametersId {
        self.read_callable_identities(|table| {
            table
                .record(identity)
                .map(|record| record.parameters)
                .unwrap_or_default()
        })
    }

    pub fn callable_identity_result_dispatch(
        &self,
        identity: CallableIdentityId,
    ) -> CallableResultDispatchId {
        self.read_callable_identities(|table| {
            table
                .record(identity)
                .map(|record| record.result_dispatch)
                .unwrap_or_default()
        })
    }

    pub fn callable_identity_text(&self, identity: CallableIdentityId) -> String {
        self.read_callable_identities(|table| {
            table
                .record(identity)
                .map(|record| record.text.as_ref().to_owned())
                .unwrap_or_default()
        })
    }

    pub fn machine_callable_identity_text(&self, machine: &Machine) -> Option<String> {
        let identity = self.machine_callable_identity(machine);
        identity
            .is_valid()
            .then(|| self.callable_identity_text(identity))
    }

    pub fn trait_requirement_callable_identity_text(
        &self,
        trait_definition: &TraitDefinition,
        requirement: &StateSignature,
    ) -> String {
        self.callable_identity_text(
            self.trait_requirement_callable_identity(trait_definition, requirement),
        )
    }

    pub fn callable_parameters_text(&self, parameters: CallableParametersId) -> String {
        self.read_callable_identities(|table| {
            parameters
                .slot()
                .and_then(|slot| table.parameters.get(slot))
                .map(|parameters| parameters.as_ref().to_owned())
                .unwrap_or_default()
        })
    }

    pub fn callable_result_dispatch_text(&self, dispatch: CallableResultDispatchId) -> String {
        self.read_callable_identities(|table| {
            dispatch
                .slot()
                .and_then(|slot| table.result_dispatches.get(slot))
                .map(NormalizedResultDispatchSet::identity)
                .unwrap_or_default()
        })
    }

    fn read_callable_identities<R>(&self, read: impl FnOnce(&CallableIdentityTable) -> R) -> R {
        self.callable_identities.with(read)
    }
}
#[cfg(test)]
mod tests {
    use crate::source_state::TypedTrees;
    use crate::source_state::machine::Machine;
    use crate::source_state::name::Identifier;
    use crate::source_state::signature::StateSignature;
    use crate::source_state::state::State;
    use crate::source_state::trait_definition::TraitDefinition;
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn nested_callable_keeps_its_identity_when_only_its_body_is_selected() {
        use super::super::lifetime_parameters::{
            lifetime_parameter_identity, portable_lifetime_parameter_identity,
        };

        let mut symbols = SymbolTableBuilder::new();
        let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("expect"));
        let child = symbols
            .insert_children(
                owner,
                [(SymbolKind::Machine, SymbolNameRef::Static("passed"))],
            )
            .handle_at(0);
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let states = program.machine_states.insert_many([State::default()]);
        program.push_machine(Machine {
            symbol: owner,
            name: Identifier::generated("expect"),
            lifetime_parameters: vec![Identifier::generated("input")],
            states,
            ..Default::default()
        });
        let nested = Machine {
            symbol: child,
            name: Identifier::generated("passed"),
            states,
            ..Default::default()
        };
        let original = program.machine_callable_identity_text(&nested).unwrap();
        let region = lifetime_parameter_identity(&program, child, "input").unwrap();
        assert_eq!(region.declaration, owner);
        let original_region = portable_lifetime_parameter_identity(&program, region).unwrap();

        program.roots.machines = Default::default();
        program.push_machine(nested);
        assert!(program.machine_by_symbol(owner).is_none());
        let selected = program.machine_by_symbol(child).unwrap();
        assert_eq!(
            lifetime_parameter_identity(&program, child, "input"),
            Some(region)
        );
        assert_eq!(
            portable_lifetime_parameter_identity(&program, region),
            Some(original_region)
        );
        assert_eq!(
            program.machine_callable_identity_text(selected),
            Some(original)
        );
    }

    #[test]
    fn callable_identity_reads_the_supplied_machine_not_its_address() {
        let mut symbols = SymbolTableBuilder::new();
        let symbol = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("first"));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let states = program.machine_states.insert_many([State::default()]);
        let mut machine = Machine {
            symbol,
            name: Identifier::generated("first"),
            states,
            ..Default::default()
        };
        let original = program.machine_callable_identity(&machine);
        assert!(original.is_valid());
        machine.name = Identifier::generated("second");
        let changed = program.machine_callable_identity(&machine);
        let cold = program.clone().machine_callable_identity(&machine);
        assert_eq!(changed, cold);
        assert_ne!(changed, original);
        machine.name = Identifier::generated("first");
        assert_eq!(program.machine_callable_identity(&machine), original);
        program
            .statement_table
            .insert(crate::source_state::statement::StatementNode::default());
        assert_eq!(program.machine_callable_identity(&machine), original);
        program
            .callable_identities
            .with(|table| assert_eq!(table.records.len(), 2));
    }

    #[test]
    fn callable_identity_reads_the_supplied_requirement_not_its_address() {
        let mut symbols = SymbolTableBuilder::new();
        let owner = symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("Order"));
        let program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let definition = TraitDefinition {
            symbol: owner,
            name: Identifier::generated("Order"),
            ..Default::default()
        };
        let mut requirement = StateSignature {
            name: Identifier::generated("first"),
            ..Default::default()
        };
        let original = program.trait_requirement_callable_identity(&definition, &requirement);
        assert!(original.is_valid());
        requirement.name = Identifier::generated("second");
        let changed = program.trait_requirement_callable_identity(&definition, &requirement);
        let cold = program
            .clone()
            .trait_requirement_callable_identity(&definition, &requirement);
        assert_eq!(changed, cold);
        assert_ne!(changed, original);
    }

    #[test]
    fn callable_identity_reads_the_supplied_operator_not_its_address() {
        let mut program = TypedTrees::default();
        let first = program
            .operator_path_members
            .insert_many([Identifier::generated("first")]);
        let second = program
            .operator_path_members
            .insert_many([Identifier::generated("second")]);
        for is_boundary in [false, true] {
            let mut operator = crate::source_state::operator::OperatorDefinition {
                is_boundary,
                name: first,
                ..Default::default()
            };
            let identity =
                |program: &TypedTrees,
                 operator: &crate::source_state::operator::OperatorDefinition| {
                    if is_boundary {
                        program.boundary_operator_requirement_callable_identity(operator)
                    } else {
                        program.operator_callable_identity(operator)
                    }
                };
            let original = identity(&program, &operator);
            assert!(original.is_valid());
            operator.name = second;
            let changed = identity(&program, &operator);
            assert_eq!(changed, identity(&program.clone(), &operator));
            assert_ne!(changed, original);
            operator.name = first;
            assert_eq!(identity(&program, &operator), original);
        }
    }
}
