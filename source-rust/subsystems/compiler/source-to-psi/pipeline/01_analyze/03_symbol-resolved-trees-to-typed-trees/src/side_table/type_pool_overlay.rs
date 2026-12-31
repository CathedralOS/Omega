//! Stage 03 uses one ID space over a frozen declaration prefix and each
//! worker's private suffix. Argument offsets follow the same convention.
use super::*;
use std::hash::{Hash, Hasher};
use typed_trees::side_table::{TypePool, TypeRow};

pub(super) struct TyperTables<'input> {
    pub(super) type_pool: TypePoolOverlay<'input>,
    table: TypedSideTable,
}
impl std::ops::Deref for TyperTables<'_> {
    type Target = TypedSideTable;
    fn deref(&self) -> &Self::Target {
        &self.table
    }
}
impl std::ops::DerefMut for TyperTables<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.table
    }
}
impl TyperTables<'_> {
    pub(super) fn new(mut table: TypedSideTable) -> Self {
        let local = std::mem::take(&mut table.type_pool);
        Self {
            type_pool: TypePoolOverlay {
                local,
                base: None,
                reused_parameters: Default::default(),
                secrecy_variants: None,
            },
            table,
        }
    }
    pub(super) fn finish(mut self) -> TypedSideTable {
        assert!(self.type_pool.base.is_none());
        self.table.type_pool = self.type_pool.local;
        self.table
    }
}

#[derive(PartialEq, Eq, Hash)]
enum TypeKey<'a> {
    Row(TypeRow),
    Array(u32, FixedArrayExtent),
    Arguments(TypeKind, u32, &'a [u32]),
}
impl TypeKey<'_> {
    fn hash_key(&self) -> u64 {
        let mut hash = std::collections::hash_map::DefaultHasher::new();
        self.hash(&mut hash);
        hash.finish()
    }
}

pub(super) struct DeclarationCatalog<'a> {
    pool: &'a TypePool,
    heads: FlatFnvMap<u64, u32>,
    previous: arena::Arena<u32>,
    secrecy_variants: Option<(u32, u32)>,
}
impl<'a> DeclarationCatalog<'a> {
    pub(super) fn new(pool: &'a TypePool, secrecy_variants: Option<(u32, u32)>) -> Self {
        let mut catalog = Self {
            pool,
            heads: FlatFnvMap::with_capacity(pool.len()),
            previous: arena::Arena::with_capacity(pool.len()),
            secrecy_variants,
        };
        for slot in 0..pool.len() {
            let key = catalog.key(slot).hash_key();
            let previous = catalog
                .heads
                .insert(key, TypeId::from_zero_based(slot).raw())
                .unwrap_or(0);
            catalog.previous.insert(previous);
        }
        catalog
    }
    fn key(&self, slot: usize) -> TypeKey<'_> {
        let row = self.pool.rows[slot];
        match row.kind {
            TypeKind::Tuple | TypeKind::Machine => TypeKey::Arguments(
                row.kind,
                row.data_third,
                self.pool.arguments_slice(row.data_first, row.data_second),
            ),
            TypeKind::GenericInstance => TypeKey::Arguments(
                row.kind,
                row.data_first,
                self.pool.arguments_slice(row.data_second, row.data_third),
            ),
            TypeKind::Array => TypeKey::Array(
                row.data_first,
                self.pool.array_extent(TypeId::from_zero_based(slot)),
            ),
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Data
            | TypeKind::GenericParam
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => TypeKey::Row(row),
        }
    }
    fn find(&self, key: TypeKey<'_>) -> Option<TypeId> {
        let mut cursor = *self.heads.get(key.hash_key())?;
        while let Some(id) = TypeId::new(cursor) {
            let slot = id.zero_based_index();
            if self.key(slot) == key {
                return Some(id);
            }
            cursor = self.previous.storage_slice()[slot];
        }
        None
    }
}
pub(super) struct TypePoolOverlay<'a> {
    pub(super) local: TypePool,
    // Result-only substitutions reuse their source signature's argument span.
    pub(super) reused_parameters: arena::Arena<(usize, u32)>,
    pub(super) secrecy_variants: Option<(u32, u32)>,
    base: Option<&'a DeclarationCatalog<'a>>,
}
impl<'a> TypePoolOverlay<'a> {
    pub(super) fn worker(base: &'a DeclarationCatalog<'a>) -> Self {
        let mut local = TypePool::new();
        local.rows.clear();
        Self {
            local,
            base: Some(base),
            reused_parameters: Default::default(),
            secrecy_variants: base.secrecy_variants,
        }
    }
    fn base_len(&self) -> usize {
        self.base.map_or(0, |catalog| catalog.pool.len())
    }
    fn argument_base(&self) -> u32 {
        self.base
            .map_or(0, |catalog| catalog.pool.arguments.len() as u32)
    }
    fn physical(&self, id: TypeId) -> (&TypePool, TypeId) {
        if let Some(base) = self.base {
            if id.zero_based_index() < base.pool.len() {
                return (base.pool, id);
            }
            return (
                &self.local,
                TypeId::from_zero_based(id.zero_based_index() - base.pool.len()),
            );
        }
        (&self.local, id)
    }
    pub(super) fn row(&self, id: TypeId) -> Option<TypeRow> {
        let (pool, physical) = self.physical(id);
        let mut row = pool.row(physical)?;
        if self.base.is_some() && id.zero_based_index() >= self.base_len() {
            if matches!(row.kind, TypeKind::Machine | TypeKind::Tuple) {
                row.data_first += self.argument_base();
            }
            if row.kind == TypeKind::GenericInstance {
                row.data_second += self.argument_base();
            }
        }
        Some(row)
    }
    pub(super) fn arguments_slice(&self, start: u32, count: u32) -> &[u32] {
        let offset = self.argument_base();
        if let Some(base) = self.base
            && start < offset
        {
            return base.pool.arguments_slice(start, count);
        }
        self.local.arguments_slice(start - offset, count)
    }
    pub(super) fn argument(&self, slot: usize) -> Option<&u32> {
        self.arguments_slice(slot as u32, 1).first()
    }
    fn intern_key(
        &mut self,
        key: TypeKey<'_>,
        create: impl FnOnce(&mut TypePool) -> TypeId,
    ) -> TypeId {
        if let Some(base) = self.base
            && let Some(id) = base.find(key)
        {
            return id;
        }
        let local = create(&mut self.local);
        TypeId::from_zero_based(self.base_len() + local.zero_based_index())
    }
    pub(super) fn intern(
        &mut self,
        kind: TypeKind,
        data_first: u32,
        data_second: u32,
        data_third: u32,
    ) -> TypeId {
        self.intern_key(
            TypeKey::Row(TypeRow {
                kind,
                data_first,
                data_second,
                data_third,
            }),
            |pool| pool.intern(kind, data_first, data_second, data_third),
        )
    }
    pub(super) fn replace_result(&mut self, original: TypeId, result: TypeId) -> TypeId {
        let row = self.row(original).expect("existing machine signature");
        if self.base.is_none() {
            return self.local.intern(
                TypeKind::Machine,
                row.data_first,
                row.data_second,
                result.raw(),
            );
        }
        let parameters: Vec<_> = self
            .arguments_slice(row.data_first, row.data_second)
            .iter()
            .map(|&raw| TypeId::new(raw).expect("machine parameter"))
            .collect();
        let before = self.local.len();
        let id = self.intern_machine(&parameters, result);
        if self.local.len() != before {
            self.reused_parameters.insert((before, original.raw()));
        }
        id
    }
    pub(super) fn intern_generic_instance(&mut self, symbol: u32, arguments: &[u32]) -> TypeId {
        self.intern_key(
            TypeKey::Arguments(TypeKind::GenericInstance, symbol, arguments),
            |pool| pool.intern_generic_instance(symbol, arguments),
        )
    }
    pub(super) fn intern_tuple(&mut self, elements: &[TypeId]) -> TypeId {
        self.intern_signature(elements, None)
    }
    pub(super) fn intern_machine(&mut self, parameters: &[TypeId], result: TypeId) -> TypeId {
        self.intern_signature(parameters, Some(result))
    }
    fn intern_signature(&mut self, parameters: &[TypeId], result: Option<TypeId>) -> TypeId {
        if let Some(base) = self.base {
            let raw: Vec<_> = parameters.iter().map(|id| id.raw()).collect();
            let kind = if result.is_some() {
                TypeKind::Machine
            } else {
                TypeKind::Tuple
            };
            if let Some(id) = base.find(TypeKey::Arguments(
                kind,
                result.map_or(0, TypeId::raw),
                &raw,
            )) {
                return id;
            }
        }
        let id = match result {
            Some(result) => self.local.intern_machine(parameters, result),
            None => self.local.intern_tuple(parameters),
        };
        TypeId::from_zero_based(self.base_len() + id.zero_based_index())
    }
    pub(super) fn intern_array(
        &mut self,
        element: TypeId,
        extent: FixedArrayExtent,
    ) -> Option<TypeId> {
        if let Some(base) = self.base
            && let Some(id) = base.find(TypeKey::Array(element.raw(), extent))
        {
            return Some(id);
        }
        let id = self.local.intern_array(element, extent)?;
        Some(TypeId::from_zero_based(
            self.base_len() + id.zero_based_index(),
        ))
    }
    pub(super) fn array_extent(&self, id: TypeId) -> FixedArrayExtent {
        let (pool, physical) = self.physical(id);
        pool.array_extent(physical)
    }
    pub(super) fn scalar_name(&self, id: TypeId) -> Option<String> {
        let (pool, physical) = self.physical(id);
        pool.scalar_name(physical)
    }
    pub(super) fn kind(&self, id: TypeId) -> Option<TypeKind> {
        self.row(id).map(|row| row.kind)
    }
    pub(super) fn intern_data(&mut self, symbol: u32) -> TypeId {
        self.intern(TypeKind::Data, symbol, 0, 0)
    }
    pub fn intern_boolean(&mut self, width: u64) -> Option<TypeId> {
        if width == 0 {
            return None;
        }
        Some(self.intern(TypeKind::Bool, 0, width as u32, (width >> 32) as u32))
    }

    /// Interns a reference type (`@T` or `@mutable T`).
    #[inline]
    pub fn intern_reference(&mut self, referent: TypeId, access: u32) -> TypeId {
        self.intern(TypeKind::Reference, referent.raw(), access, 0)
    }

    /// Interns a slice type (`[T]`).
    #[inline]
    pub fn intern_slice(&mut self, element: TypeId) -> TypeId {
        self.intern(TypeKind::Slice, element.raw(), 0, 0)
    }

    pub fn intern_const_u64(&mut self, value: u64) -> TypeId {
        let low_bits = (value & u64::from(u32::MAX)) as u32;
        let high_bits = (value >> 32) as u32;
        self.intern(
            TypeKind::ConstInteger,
            TypeId::U64.raw(),
            low_bits,
            high_bits,
        )
    }

    /// Extracts the literal `u64` value from a `u64` [`TypeKind::ConstInteger`] row.
    pub fn const_bool_value(&self, id: TypeId) -> Option<bool> {
        let (pool, physical) = self.physical(id);
        pool.const_bool_value(physical)
    }
    pub fn const_u64_value(&self, type_id: TypeId) -> Option<u64> {
        let row = self.row(type_id)?;
        if row.kind != TypeKind::ConstInteger || row.data_first != TypeId::U64.raw() {
            return None;
        }
        Some(u64::from(row.data_second) | (u64::from(row.data_third) << 32))
    }

    /// Interns a `bool` const static argument.
    #[inline]
    pub fn intern_const_bool(&mut self, value: bool) -> TypeId {
        self.intern(
            TypeKind::ConstInteger,
            TypeId::BOOL.raw(),
            u32::from(value),
            0,
        )
    }

    /// Returns `true` when `type_id` is a fixed integer or untyped integer literal type.
    #[inline]
    pub fn is_integer(&self, type_id: TypeId) -> bool {
        matches!(
            self.kind(type_id),
            Some(TypeKind::Int | TypeKind::UntypedInt)
        )
    }

    /// Returns `true` when `type_id` is a fixed float or untyped float literal type.
    #[inline]
    pub fn is_float(&self, type_id: TypeId) -> bool {
        matches!(
            self.kind(type_id),
            Some(TypeKind::Float | TypeKind::UntypedFloat)
        )
    }

    /// Returns `true` when `type_id` is numeric (integer or floating-point).
    #[inline]
    pub fn is_numeric(&self, type_id: TypeId) -> bool {
        self.is_integer(type_id) || self.is_float(type_id)
    }

    pub fn peel_references(&self, current: TypeId) -> TypeId {
        let Some(row) = self.row(current) else {
            return current;
        };
        if row.kind != TypeKind::Reference {
            return current;
        }
        self.peel_references_loop(current)
    }

    fn peel_references_loop(&self, mut current: TypeId) -> TypeId {
        // Bound iterations by total pool rows so malformed cyclic reference chains still terminate.
        let max_steps = self.base_len() + self.local.len();
        for _ in 0..max_steps {
            let Some(row) = self.row(current) else {
                break;
            };
            if row.kind != TypeKind::Reference {
                break;
            }
            let Some(inner) = TypeId::new(row.data_first) else {
                break;
            };
            current = inner;
        }
        current
    }

    /// Returns `true` when `actual` is directly compatible with `expected` (including `Never`
    /// and untyped numeric literal materialization).
    #[inline]
    pub fn types_compatible(&self, expected: TypeId, actual: TypeId) -> bool {
        if expected == actual || actual == TypeId::NEVER {
            return true;
        }
        matches!(
            (self.kind(expected), self.kind(actual)),
            (Some(TypeKind::Int), Some(TypeKind::UntypedInt))
                | (Some(TypeKind::UntypedInt), Some(TypeKind::Int))
                | (Some(TypeKind::Float), Some(TypeKind::UntypedFloat))
                | (Some(TypeKind::UntypedFloat), Some(TypeKind::Float))
        )
    }

    /// Interns a concrete `Secret<T>` (`Classified<T, Secrecy::Secret>`) scalar type.
    #[inline]
    pub fn intern_classified_secret(&mut self, carrier: TypeId) -> TypeId {
        self.intern(
            TypeKind::ClassifiedScalar,
            carrier.raw(),
            SECRECY_MODALITY_SECRET,
            0,
        )
    }

    /// Interns a generic `Classified<T, S>` scalar type parameterized by `param_symbol`.
    #[inline]
    pub fn intern_classified_param(&mut self, carrier: TypeId, param_symbol: u32) -> TypeId {
        self.intern(
            TypeKind::ClassifiedScalar,
            carrier.raw(),
            SECRECY_MODALITY_PARAM,
            param_symbol,
        )
    }

    /// Interns a classified scalar for `modality` (`None` = `Public`, normalizing to `carrier`).
    #[inline]
    pub fn intern_classified(
        &mut self,
        carrier: TypeId,
        modality: Option<ClassifiedModality>,
    ) -> TypeId {
        match modality {
            None => carrier,
            Some(ClassifiedModality::Secret) => self.intern_classified_secret(carrier),
            Some(ClassifiedModality::Param(symbol)) => {
                self.intern_classified_param(carrier, symbol)
            }
        }
    }

    /// Returns `(carrier, modality)` if `type_id` is a non-public [`TypeKind::ClassifiedScalar`].
    #[inline]
    pub fn classified_scalar_parts(&self, type_id: TypeId) -> Option<(TypeId, ClassifiedModality)> {
        let row = self.row(type_id)?;
        if row.kind != TypeKind::ClassifiedScalar {
            return None;
        }
        let carrier = TypeId::new(row.data_first)?;
        let modality = match row.data_second {
            SECRECY_MODALITY_SECRET => ClassifiedModality::Secret,
            SECRECY_MODALITY_PARAM if row.data_third != 0 => {
                ClassifiedModality::Param(row.data_third)
            }
            _ => return None,
        };
        Some((carrier, modality))
    }

    /// Returns `true` when `carrier` is an admitted concrete plain fixed-width integer or Boolean.
    #[inline]
    pub fn is_admitted_classified_carrier(&self, carrier: TypeId) -> bool {
        let Some(row) = self.row(carrier) else {
            return false;
        };
        match row.kind {
            TypeKind::Bool => true,
            TypeKind::Int => row.data_second > 0 && row.data_third == 0,
            TypeKind::Unit
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Data
            | TypeKind::GenericParam
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::Tuple
            | TypeKind::GenericInstance
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => false,
        }
    }

    /// Returns `true` when `type_id` is a non-public classified scalar.
    #[inline]
    pub fn is_classified_scalar(&self, type_id: TypeId) -> bool {
        self.kind(type_id) == Some(TypeKind::ClassifiedScalar)
    }

    /// Returns the underlying scalar carrier if `type_id` is classified, or `type_id` unchanged.
    #[inline]
    pub fn peel_classified_carrier(&self, type_id: TypeId) -> TypeId {
        self.classified_scalar_parts(type_id)
            .map_or(type_id, |(carrier, _)| carrier)
    }

    /// Returns `true` for bare unsized `bool` or `Classified<bool, _>`.
    #[inline]
    pub fn is_truth_only_boolean_or_classified(&self, type_id: TypeId) -> bool {
        let carrier = self.peel_classified_carrier(type_id);
        self.row(carrier)
            .is_some_and(TypeRow::is_truth_only_boolean)
    }

    /// Returns `Some(false)` for `Secrecy::Public`, `Some(true)` for `Secrecy::Secret`,
    /// or `None` for any other type.
    #[inline]
    pub fn secrecy_variant_kind(&self, type_id: TypeId) -> Option<bool> {
        let (public_sym, secret_sym) = self.secrecy_variants?;
        let row = self.row(type_id)?;
        if row.kind != TypeKind::Data {
            return None;
        }
        if row.data_first == public_sym {
            Some(false)
        } else if row.data_first == secret_sym {
            Some(true)
        } else {
            None
        }
    }

    /// Interns the canonical `TypeId` for `Secrecy::Public` (`false`) or `Secrecy::Secret` (`true`).
    #[inline]
    pub fn intern_secrecy_variant(&mut self, is_secret: bool) -> Option<TypeId> {
        let (public_sym, secret_sym) = self.secrecy_variants?;
        let sym = if is_secret { secret_sym } else { public_sym };
        Some(self.intern_data(sym))
    }

    /// Unifies two types, preferring concrete types over `Never` and untyped literals.
    #[inline]
    pub fn unify_types(&self, first: TypeId, second: TypeId) -> Option<TypeId> {
        if first == second {
            return Some(first);
        }
        if first == TypeId::NEVER {
            return Some(second);
        }
        if second == TypeId::NEVER {
            return Some(first);
        }
        match (self.kind(first), self.kind(second)) {
            (Some(TypeKind::UntypedInt), Some(TypeKind::Int))
            | (Some(TypeKind::UntypedFloat), Some(TypeKind::Float)) => Some(second),
            (Some(TypeKind::Int), Some(TypeKind::UntypedInt))
            | (Some(TypeKind::Float), Some(TypeKind::UntypedFloat)) => Some(first),
            _ => None,
        }
    }
}
