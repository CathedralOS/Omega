// We hold generic parameter tables, builtin type lowering, bounded type substitution, and structural generic argument inference for Stage 03's side-table typer.

use super::TypePoolOverlay as TypePool;
use numeric_literals::{FloatFormat, LandedIntegerType};
use numerics::integer_carrier::positive_decimal_width;
use symbol_resolved_trees::side_table::SymbolId;
use typed_trees::side_table::{ClassifiedModality, FixedArrayExtent, TypeId, TypeKind};

// Caps recursive substitution and inference so cyclic or pathological generic nests terminate cleanly.
const MAX_SUBSTITUTION_DEPTH: usize = 32;

#[derive(Debug, Clone)]
pub(super) struct GenericParamEntry {
    pub(super) owner_symbol: u32, // Raw SymbolId of the declaring item, or synthetic signature owner key.
    pub(super) param_index: u32, // Positional index in the owner's parameter list (1000+ for existential witness fields).
    pub(super) param_name: std::sync::Arc<str>, // Source spelling used for fallback name matching in scopes without symbols.
    pub(super) param_symbol: Option<SymbolId>, // Lazily backfilled on first resolved reference when declaration lookup had none.
    pub(super) is_const: bool, // True for both `const` and value parameters; distinguishes them from type parameters.
    pub(super) is_value_param: bool, // True for value parameters (`Index: u32`), which accept runtime values rather than only compile-time constants.
    pub(super) is_machine: bool, // True for `machine` callback generic parameters (`TypeParameterKind::Machine`).
    // Public applications omit existential binders. Keep the declaration
    // index above for named openings and the compact index for substitution.
    pub(super) public_index: Option<u32>,
    pub(super) const_type: Option<TypeId>, // Lowered carrier type for `const`/value parameters; None for type parameters.
}

/// Keep registration order even when lowering a parameter registers another
/// owner. Symbol and type backfills update the original rows in place.
#[derive(Default, Clone)]
pub(super) struct GenericParameters {
    entries: Vec<GenericParamEntry>,
    by_owner: super::RowGroups<u32>,
    by_symbol: arena::FlatFnvMap<u32, usize>,
    witnesses: Vec<usize>,
    value_params: Vec<usize>,
}

impl GenericParameters {
    pub(super) fn push(&mut self, entry: GenericParamEntry) {
        let index = self.entries.len();
        if entry.public_index.is_none() {
            self.witnesses.push(index);
        }
        if entry.is_value_param {
            self.value_params.push(index);
        }
        if let Some(symbol) = entry.param_symbol {
            self.by_symbol.insert(symbol.raw(), index);
        }
        self.by_owner.append(entry.owner_symbol);
        self.entries.push(entry);
    }

    #[inline]
    pub(super) fn owner_indices(&self, owner: u32) -> impl Iterator<Item = usize> + Clone + '_ {
        self.by_owner.indices(owner)
    }

    #[inline]
    pub(super) fn owner_count(&self, owner: u32) -> usize {
        self.by_owner
            .groups
            .get(owner)
            .map_or(0, |chain| chain.count as usize)
    }

    #[inline]
    pub(super) fn for_owner(&self, owner: u32) -> impl Iterator<Item = &GenericParamEntry> + Clone {
        self.owner_indices(owner).map(|index| &self.entries[index])
    }

    #[inline]
    pub(super) fn param_by_index(
        &self,
        owner: u32,
        parameter_index: u32,
    ) -> Option<&GenericParamEntry> {
        self.for_owner(owner)
            .find(|entry| entry.param_index == parameter_index)
    }

    #[inline]
    pub(super) fn param_index_for(&self, owner: u32, parameter_index: u32) -> Option<usize> {
        self.owner_indices(owner)
            .find(|&index| self.entries[index].param_index == parameter_index)
    }

    #[inline]
    pub(super) fn get_mut_by_owner_and_index(
        &mut self,
        owner: u32,
        parameter_index: u32,
    ) -> Option<&mut GenericParamEntry> {
        let index = self.param_index_for(owner, parameter_index)?;
        Some(&mut self.entries[index])
    }

    #[inline]
    pub(super) fn is_const_param(&self, owner: u32, parameter_index: u32) -> bool {
        self.for_owner(owner)
            .any(|entry| entry.param_index == parameter_index && entry.is_const)
    }

    #[inline]
    pub(super) fn is_owner_param_symbol(&self, owner: u32, parameter_symbol_raw: u32) -> bool {
        self.for_owner(owner)
            .any(|entry| entry.param_symbol.map(SymbolId::raw) == Some(parameter_symbol_raw))
    }

    #[inline]
    pub(super) fn by_param_symbol(&self, symbol: SymbolId) -> Option<&GenericParamEntry> {
        self.by_param_symbol_raw(symbol.raw())
    }

    #[inline]
    pub(super) fn by_param_symbol_raw(&self, symbol_raw: u32) -> Option<&GenericParamEntry> {
        let &index = self.by_symbol.get(symbol_raw)?;
        self.entries.get(index)
    }

    #[inline]
    pub(super) fn has_public_param(&self, owner: u32) -> bool {
        self.for_owner(owner)
            .any(|entry| entry.public_index.is_some())
    }

    #[inline]
    pub(super) fn is_witness_at(&self, owner: u32, position: u32) -> bool {
        self.for_owner(owner)
            .any(|entry| entry.param_index == position && entry.public_index.is_none())
    }

    #[inline]
    pub(super) fn is_witness(&self, symbol: SymbolId) -> bool {
        self.witnesses
            .iter()
            .any(|&index| self.entries[index].param_symbol == Some(symbol))
    }

    #[inline]
    pub(super) fn is_witness_or_synthetic(&self, symbol_raw: u32) -> bool {
        self.witnesses.iter().any(|&index| {
            let entry = &self.entries[index];
            entry
                .param_symbol
                .is_some_and(|sym| sym.raw() == symbol_raw)
                || ((entry
                    .owner_symbol
                    .wrapping_mul(1024)
                    .wrapping_add(entry.param_index + 1)
                    | 0x4000_0000)
                    == symbol_raw)
        })
    }

    #[inline]
    pub(super) fn is_value_param_symbol(&self, symbol: SymbolId) -> bool {
        self.value_params
            .iter()
            .any(|&index| self.entries[index].param_symbol == Some(symbol))
    }

    /// Returns the canonical parameter symbol for `(owner, param_index)`, backfilling
    /// any unset entry with `symbol` and keeping `by_symbol` synchronized.
    pub(super) fn backfill_param_symbol(
        &mut self,
        owner: u32,
        parameter_index: u32,
        symbol: SymbolId,
    ) -> SymbolId {
        let mut canonical = symbol;
        for index in self.by_owner.indices(owner) {
            let entry = &mut self.entries[index];
            if entry.param_index == parameter_index {
                if let Some(existing) = entry.param_symbol {
                    canonical = existing;
                } else {
                    entry.param_symbol = Some(symbol);
                    self.by_symbol.insert(symbol.raw(), index);
                }
            }
        }
        canonical
    }
}

impl std::ops::Deref for GenericParameters {
    type Target = [GenericParamEntry];
    fn deref(&self) -> &Self::Target {
        &self.entries
    }
}

impl std::ops::DerefMut for GenericParameters {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.entries
    }
}

#[derive(Debug, Clone)]
pub(super) struct ActiveGenericParam {
    pub(super) param_symbol: Option<SymbolId>, // Matches resolved `const` parameter references by symbol identity.
    pub(super) owner_symbol: u32,              // Declaring item or synthetic signature owner key.
    pub(super) param_index: u32, // Positional index in the owner's generic parameter list.
    pub(super) param_name: std::sync::Arc<str>, // Source spelling matched for non-const type parameters in scope.
    pub(super) is_const: bool, // Controls whether references yield the carrier type or a `GenericParam` binder.
    pub(super) is_machine: bool, // True for `machine` callback generic parameters (`TypeParameterKind::Machine`).
    pub(super) const_type: Option<TypeId>, // Lowered carrier type when `is_const` is true.
}

/// Fast read-only check rejecting non-builtin identifier spellings before
/// symbol lookup or binary search over `resolved.builtin_types`.
#[inline]
pub(super) fn is_builtin_type_spelling_candidate(name: &str) -> bool {
    let bytes = name.as_bytes();
    let Some(&first_byte) = bytes.first() else {
        return false;
    };
    match first_byte {
        b'u' => {
            if bytes.len() == 1 || name == "unit" {
                return true;
            }
            bytes[1] != b'0' && bytes[1..].iter().all(u8::is_ascii_digit)
        }
        b'i' => {
            if bytes.len() == 1 {
                return true;
            }
            bytes[1] != b'0' && bytes[1..].iter().all(u8::is_ascii_digit)
        }
        b'b' => {
            if name == "bool" {
                return true;
            }
            bytes.len() > 4
                && &bytes[..4] == b"bool"
                && bytes[4] != b'0'
                && bytes[4..].iter().all(u8::is_ascii_digit)
        }
        b'U' => name == "Unit",
        b'P' => name == "Prop",
        b'n' => name == "never",
        b's' => name == "str",
        b'c' => name == "char",
        b'I' => name == "Int",
        b'a' => name == "address",
        b'f' => matches!(name, "f32" | "f64"),
        _ => false,
    }
}

/// Builtins whose IDs are fixed before signature lowering starts.
pub(super) fn fixed_builtin_type(name: &str) -> Option<TypeId> {
    match name {
        "unit" | "Unit" => Some(TypeId::UNIT),
        "bool" | "Prop" => Some(TypeId::BOOL),
        "never" => Some(TypeId::NEVER),
        "str" => Some(TypeId::STR),
        "char" => Some(TypeId::U32),
        "Int" => Some(TypeId::UNTYPED_INT),
        "u8" => Some(TypeId::U8),
        "u16" => Some(TypeId::U16),
        "u32" => Some(TypeId::U32),
        "u64" => Some(TypeId::U64),
        "i8" => Some(TypeId::I8),
        "i16" => Some(TypeId::I16),
        "i32" => Some(TypeId::I32),
        "i64" => Some(TypeId::I64),
        "address" => Some(TypeId::ADDRESS),
        "f32" => Some(TypeId::F32),
        "f64" => Some(TypeId::F64),
        _ => None,
    }
}

/// Lowers any Omega builtin type spelling, including `Unit`, `char`, `address`,
/// `f32`/`f64`, and arbitrary-width integers `u1`..`u128` / `i1`..`i128`.
pub(super) fn builtin_type_from_name(pool: &mut TypePool, name: &str) -> Option<TypeId> {
    if let Some(fixed) = fixed_builtin_type(name) {
        return Some(fixed);
    }
    match name {
        "i" => Some(pool.intern(TypeKind::Int, 1, 0, 1)),
        "u" => Some(pool.intern(TypeKind::Int, 0, 0, 1)),
        _ if let Some(digits) = name.strip_prefix("bool") => {
            pool.intern_boolean(positive_decimal_width(digits)?.get())
        }
        _ => parse_arbitrary_width_integer(pool, name),
    }
}

fn parse_arbitrary_width_integer(pool: &mut TypePool, name: &str) -> Option<TypeId> {
    let bytes = name.as_bytes();
    if bytes.len() < 2 {
        return None;
    }
    let signed = match bytes[0] {
        b'u' => 0u32,
        b'i' => 1u32,
        _ => return None,
    };
    let width_str = &name[1..];
    if width_str.starts_with('0') {
        return None;
    }
    let bit_width: u32 = width_str.parse().ok()?;
    if bit_width == 0 {
        return None;
    }
    Some(pool.intern(TypeKind::Int, signed, bit_width, 0))
}

pub(super) fn type_id_from_landed_integer(
    pool: &mut TypePool,
    landed: LandedIntegerType,
) -> TypeId {
    if matches!(landed, LandedIntegerType::Addr) {
        return TypeId::ADDRESS;
    }
    match (landed.is_signed(), landed.bit_width()) {
        (false, Some(8)) => TypeId::U8,
        (false, Some(16)) => TypeId::U16,
        (false, Some(32)) => TypeId::U32,
        (false, Some(64)) => TypeId::U64,
        (true, Some(8)) => TypeId::I8,
        (true, Some(16)) => TypeId::I16,
        (true, Some(32)) => TypeId::I32,
        (true, Some(64)) => TypeId::I64,
        (signed, Some(bit_width)) if (1..=u64::from(u16::MAX)).contains(&bit_width) => {
            pool.intern(TypeKind::Int, u32::from(signed), bit_width as u32, 0)
        }
        (true, None) => pool.intern(TypeKind::Int, 1, 0, 1),
        (false, None) => pool.intern(TypeKind::Int, 0, 0, 1),
        _ => TypeId::UNTYPED_INT,
    }
}

pub(super) fn type_id_from_float_format(format: FloatFormat) -> TypeId {
    match format {
        FloatFormat::F32 => TypeId::F32,
        FloatFormat::F64 => TypeId::F64,
    }
}

/// Builds `(generic_param_symbol_raw, concrete_type_id)` pairs for `owner_symbol` given
/// positional `type_arguments` (covering both type and const generic parameters).
pub(super) fn generic_bindings_for_owner(
    generic_parameters: &GenericParameters,
    owner_symbol: u32,
    type_arguments: &[u32],
) -> Vec<(u32, TypeId)> {
    if type_arguments.is_empty() {
        return Vec::new();
    }
    let parameters = generic_parameters.for_owner(owner_symbol);
    let mut public_count = 0;
    let mut const_count = 0;
    for parameter in parameters.clone() {
        if parameter.public_index.is_some() {
            public_count += 1;
            const_count += usize::from(parameter.is_const);
        }
    }

    // Inferred types can be omitted when only const arguments are supplied.
    let const_only = type_arguments.len() < public_count && type_arguments.len() == const_count;
    let mut bindings = Vec::with_capacity(type_arguments.len().min(public_count));
    let mut const_position = 0;
    for parameter in parameters {
        let Some(public_index) = parameter.public_index else {
            continue;
        };
        let position = if const_only {
            if !parameter.is_const {
                continue;
            }
            let position = const_position;
            const_position += 1;
            position
        } else {
            public_index as usize
        };
        if let Some(symbol) = parameter.param_symbol
            && let Some(&argument) = type_arguments.get(position)
            && let Some(argument_type) = TypeId::new(argument)
        {
            bindings.push((symbol.raw(), argument_type));
        }
    }
    bindings
}

/// Recursively substitutes [`TypeKind::GenericParam`] occurrences in `type_id` using `bindings`.
pub(super) fn substitute_type(
    pool: &mut TypePool,
    type_id: TypeId,
    bindings: &[(u32, TypeId)],
) -> TypeId {
    substitute_type_with_applications(pool, type_id, bindings, |_| {})
}

/// Report each application whose arguments changed, even when interning
/// returns an existing type. Wrappers need no separate traversal.
pub(super) fn substitute_type_with_applications(
    pool: &mut TypePool,
    type_id: TypeId,
    bindings: &[(u32, TypeId)],
    mut on_application: impl FnMut(TypeId),
) -> TypeId {
    if bindings.is_empty() {
        return type_id;
    }
    substitute_type_bounded(pool, type_id, bindings, 0, &mut on_application)
}

fn substitute_type_bounded(
    pool: &mut TypePool,
    type_id: TypeId,
    bindings: &[(u32, TypeId)],
    depth: usize,
    on_application: &mut impl FnMut(TypeId),
) -> TypeId {
    if depth >= MAX_SUBSTITUTION_DEPTH {
        return type_id;
    }
    let Some(row) = pool.row(type_id) else {
        return type_id;
    };
    match row.kind {
        TypeKind::GenericParam | TypeKind::Data => bindings
            .iter()
            .find_map(|&(param_sym, replacement)| {
                (param_sym == row.data_first).then_some(replacement)
            })
            .unwrap_or(type_id),
        TypeKind::Reference => {
            let Some(referent) = TypeId::new(row.data_first) else {
                return type_id;
            };
            let substituted =
                substitute_type_bounded(pool, referent, bindings, depth + 1, on_application);
            if substituted == referent {
                type_id
            } else {
                pool.intern_reference(substituted, row.data_second)
            }
        }
        TypeKind::Slice => {
            let Some(element) = TypeId::new(row.data_first) else {
                return type_id;
            };
            let substituted =
                substitute_type_bounded(pool, element, bindings, depth + 1, on_application);
            if substituted == element {
                type_id
            } else {
                pool.intern_slice(substituted)
            }
        }
        TypeKind::Array => {
            let Some(element) = TypeId::new(row.data_first) else {
                return type_id;
            };
            let substituted_element =
                substitute_type_bounded(pool, element, bindings, depth + 1, on_application);
            let extent = pool.array_extent(type_id);
            let substituted_extent = match extent {
                FixedArrayExtent::ConstParameter { symbol_slot } => bindings
                    .iter()
                    .find_map(|&(param_sym, replacement)| {
                        if param_sym != symbol_slot {
                            return None;
                        }
                        if let Some(literal) = pool.const_u64_value(replacement) {
                            return Some(FixedArrayExtent::Literal(literal));
                        }
                        let replacement_row = pool.row(replacement)?;
                        if replacement_row.kind == TypeKind::GenericParam {
                            return Some(FixedArrayExtent::ConstParameter {
                                symbol_slot: replacement_row.data_first,
                            });
                        }
                        None
                    })
                    .unwrap_or(extent),
                other @ FixedArrayExtent::Missing
                | other @ FixedArrayExtent::Literal(_)
                | other @ FixedArrayExtent::Expression { .. } => other,
            };
            if substituted_element == element && substituted_extent == extent {
                type_id
            } else {
                pool.intern_array(substituted_element, substituted_extent)
                    .unwrap_or(type_id)
            }
        }
        TypeKind::GenericInstance => {
            let arguments = substitute_arguments(
                pool,
                row.data_second,
                row.data_third,
                bindings,
                depth,
                on_application,
                std::convert::identity,
            );
            match arguments {
                Some(arguments) => {
                    let applied = pool.intern_generic_instance(row.data_first, &arguments);
                    on_application(applied);
                    applied
                }
                None => type_id,
            }
        }
        TypeKind::Tuple | TypeKind::Machine => {
            let parameters = substitute_arguments(
                pool,
                row.data_first,
                row.data_second,
                bindings,
                depth,
                on_application,
                |raw| TypeId::new(raw).unwrap_or(TypeId::UNIT),
            );
            if row.kind == TypeKind::Tuple {
                return match parameters {
                    Some(elements) => pool.intern_tuple(&elements),
                    None => type_id,
                };
            }
            let result = TypeId::new(row.data_third).unwrap_or(TypeId::UNIT);
            let applied =
                substitute_type_bounded(pool, result, bindings, depth + 1, on_application);
            match parameters {
                Some(parameters) => pool.intern_machine(&parameters, applied),
                None if applied == result => type_id,
                None => pool.replace_result(type_id, applied),
            }
        }
        TypeKind::ClassifiedScalar => {
            let Some((carrier, modality)) = pool.classified_scalar_parts(type_id) else {
                return type_id;
            };
            let substituted_carrier =
                substitute_type_bounded(pool, carrier, bindings, depth + 1, on_application);
            let next_modality = match modality {
                ClassifiedModality::Secret => Some(ClassifiedModality::Secret),
                ClassifiedModality::Param(param_symbol) => bindings
                    .iter()
                    .find_map(|&(bound_symbol, replacement)| {
                        if bound_symbol != param_symbol {
                            return None;
                        }
                        if let Some(is_secret) = pool.secrecy_variant_kind(replacement) {
                            return Some(is_secret.then_some(ClassifiedModality::Secret));
                        }
                        let replacement_row = pool.row(replacement)?;
                        if replacement_row.kind == TypeKind::GenericParam {
                            return Some(Some(ClassifiedModality::Param(
                                replacement_row.data_first,
                            )));
                        }
                        None
                    })
                    .unwrap_or(Some(ClassifiedModality::Param(param_symbol))),
            };
            let result = pool.intern_classified(substituted_carrier, next_modality);
            if result != type_id {
                on_application(result);
            }
            result
        }
        TypeKind::Unit
        | TypeKind::Bool
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger
        | TypeKind::PolicyInteger
        | TypeKind::ConstInteger => type_id,
    }
}

/// A child may grow the pool while it is being substituted. Keep offsets
/// across recursive calls and copy the span only on the first replacement.
/// Generic arguments keep raw slots, while tuple and machine entries use TypeId.
fn substitute_arguments<T>(
    pool: &mut TypePool,
    start: u32,
    count: u32,
    bindings: &[(u32, TypeId)],
    depth: usize,
    on_application: &mut impl FnMut(TypeId),
    decode: impl Fn(u32) -> T,
) -> Option<Vec<T>> {
    let mut replacements = None;
    let length = pool.arguments_slice(start, count).len();
    for position in 0..length {
        let raw = *pool
            .argument(start as usize + position)
            .expect("argument in bounds");
        let Some(argument) = TypeId::new(raw) else {
            continue;
        };
        let applied = substitute_type_bounded(pool, argument, bindings, depth + 1, on_application);
        if applied != argument {
            let slots = replacements.get_or_insert_with(|| {
                pool.arguments_slice(start, count)
                    .iter()
                    .copied()
                    .map(&decode)
                    .collect::<Vec<_>>()
            });
            slots[position] = decode(applied.raw());
        }
    }
    replacements
}

/// Infers generic parameter bindings for `owner_symbol` by structurally matching `formal`
/// against `actual`.
pub(super) fn infer_generic_bindings(
    pool: &mut TypePool,
    generic_parameters: &GenericParameters,
    owner_symbol: u32,
    formal: TypeId,
    actual: TypeId,
    bindings: &mut Vec<(u32, TypeId)>,
) {
    infer_generic_bindings_bounded(
        pool,
        generic_parameters,
        owner_symbol,
        formal,
        actual,
        bindings,
        0,
    );
}

fn infer_generic_bindings_bounded(
    pool: &mut TypePool,
    generic_parameters: &GenericParameters,
    owner_symbol: u32,
    formal: TypeId,
    actual: TypeId,
    bindings: &mut Vec<(u32, TypeId)>,
    depth: usize,
) {
    if depth >= MAX_SUBSTITUTION_DEPTH {
        return;
    }
    let (Some(formal_row), Some(actual_row)) = (pool.row(formal), pool.row(actual)) else {
        return;
    };
    match formal_row.kind {
        TypeKind::GenericParam => {
            let parameter_symbol = formal_row.data_first;
            let belongs_to_owner =
                generic_parameters.is_owner_param_symbol(owner_symbol, parameter_symbol);
            if belongs_to_owner && !bindings.iter().any(|&(sym, _)| sym == parameter_symbol) {
                bindings.push((parameter_symbol, actual));
            }
        }
        TypeKind::Reference if actual_row.kind == TypeKind::Reference => {
            if let (Some(f_inner), Some(a_inner)) = (
                TypeId::new(formal_row.data_first),
                TypeId::new(actual_row.data_first),
            ) {
                infer_generic_bindings_bounded(
                    pool,
                    generic_parameters,
                    owner_symbol,
                    f_inner,
                    a_inner,
                    bindings,
                    depth + 1,
                );
            }
        }
        TypeKind::Slice if matches!(actual_row.kind, TypeKind::Slice | TypeKind::Array) => {
            if let (Some(f_elem), Some(a_elem)) = (
                TypeId::new(formal_row.data_first),
                TypeId::new(actual_row.data_first),
            ) {
                infer_generic_bindings_bounded(
                    pool,
                    generic_parameters,
                    owner_symbol,
                    f_elem,
                    a_elem,
                    bindings,
                    depth + 1,
                );
            }
        }
        TypeKind::Array if actual_row.kind == TypeKind::Array => {
            if let FixedArrayExtent::ConstParameter { symbol_slot } = pool.array_extent(formal)
                && let FixedArrayExtent::Literal(length) = pool.array_extent(actual)
            {
                let belongs_to_owner =
                    generic_parameters.is_owner_param_symbol(owner_symbol, symbol_slot);
                if belongs_to_owner && !bindings.iter().any(|&(sym, _)| sym == symbol_slot) {
                    let extent_type = pool.intern_const_u64(length);
                    bindings.push((symbol_slot, extent_type));
                }
            }
            if let (Some(f_elem), Some(a_elem)) = (
                TypeId::new(formal_row.data_first),
                TypeId::new(actual_row.data_first),
            ) {
                infer_generic_bindings_bounded(
                    pool,
                    generic_parameters,
                    owner_symbol,
                    f_elem,
                    a_elem,
                    bindings,
                    depth + 1,
                );
            }
        }
        TypeKind::Tuple
            if actual_row.kind == TypeKind::Tuple
                && formal_row.data_second == actual_row.data_second =>
        {
            let formal_start = formal_row.data_first as usize;
            let actual_start = actual_row.data_first as usize;
            let element_count = formal_row.data_second as usize;
            for position in 0..element_count {
                let (Some(&formal_raw), Some(&actual_raw)) = (
                    pool.argument(formal_start + position),
                    pool.argument(actual_start + position),
                ) else {
                    break;
                };
                if let (Some(formal_ty), Some(actual_ty)) =
                    (TypeId::new(formal_raw), TypeId::new(actual_raw))
                {
                    infer_generic_bindings_bounded(
                        pool,
                        generic_parameters,
                        owner_symbol,
                        formal_ty,
                        actual_ty,
                        bindings,
                        depth + 1,
                    );
                }
            }
        }
        TypeKind::Machine
            if actual_row.kind == TypeKind::Machine
                && formal_row.data_second == actual_row.data_second =>
        {
            let formal_start = formal_row.data_first as usize;
            let actual_start = actual_row.data_first as usize;
            let parameter_count = formal_row.data_second as usize;
            for position in 0..parameter_count {
                let (Some(&formal_raw), Some(&actual_raw)) = (
                    pool.argument(formal_start + position),
                    pool.argument(actual_start + position),
                ) else {
                    break;
                };
                if let (Some(formal_param), Some(actual_param)) =
                    (TypeId::new(formal_raw), TypeId::new(actual_raw))
                {
                    infer_generic_bindings_bounded(
                        pool,
                        generic_parameters,
                        owner_symbol,
                        formal_param,
                        actual_param,
                        bindings,
                        depth + 1,
                    );
                }
            }
            if let (Some(formal_ret), Some(actual_ret)) = (
                TypeId::new(formal_row.data_third),
                TypeId::new(actual_row.data_third),
            ) {
                infer_generic_bindings_bounded(
                    pool,
                    generic_parameters,
                    owner_symbol,
                    formal_ret,
                    actual_ret,
                    bindings,
                    depth + 1,
                );
            }
        }
        TypeKind::GenericInstance
            if actual_row.kind == TypeKind::GenericInstance
                && formal_row.data_first == actual_row.data_first
                && formal_row.data_third == actual_row.data_third =>
        {
            let formal_start = formal_row.data_second as usize;
            let actual_start = actual_row.data_second as usize;
            let argument_count = formal_row.data_third as usize;
            for position in 0..argument_count {
                let (Some(&formal_raw), Some(&actual_raw)) = (
                    pool.argument(formal_start + position),
                    pool.argument(actual_start + position),
                ) else {
                    break;
                };
                if let (Some(formal_ty), Some(actual_ty)) =
                    (TypeId::new(formal_raw), TypeId::new(actual_raw))
                {
                    infer_generic_bindings_bounded(
                        pool,
                        generic_parameters,
                        owner_symbol,
                        formal_ty,
                        actual_ty,
                        bindings,
                        depth + 1,
                    );
                }
            }
        }
        TypeKind::ClassifiedScalar => {
            if let Some((formal_carrier, formal_modality)) = pool.classified_scalar_parts(formal) {
                if let Some((actual_carrier, actual_modality)) =
                    pool.classified_scalar_parts(actual)
                {
                    infer_generic_bindings_bounded(
                        pool,
                        generic_parameters,
                        owner_symbol,
                        formal_carrier,
                        actual_carrier,
                        bindings,
                        depth + 1,
                    );
                    if let ClassifiedModality::Param(param_symbol) = formal_modality
                        && generic_parameters.is_owner_param_symbol(owner_symbol, param_symbol)
                        && !bindings.iter().any(|&(sym, _)| sym == param_symbol)
                    {
                        let inferred_modality = match actual_modality {
                            ClassifiedModality::Secret => pool.intern_secrecy_variant(true),
                            ClassifiedModality::Param(actual_symbol) => {
                                let actual_index = generic_parameters
                                    .by_param_symbol_raw(actual_symbol)
                                    .map_or(0, |entry| entry.param_index);
                                Some(pool.intern(
                                    TypeKind::GenericParam,
                                    actual_symbol,
                                    actual_index,
                                    0,
                                ))
                            }
                        };
                        if let Some(modality_type) = inferred_modality {
                            bindings.push((param_symbol, modality_type));
                        }
                    }
                } else if actual != TypeId::NEVER {
                    let carrier_compatible = pool.is_admitted_classified_carrier(actual)
                        || matches!(
                            actual_row.kind,
                            TypeKind::UntypedInt
                                | TypeKind::GenericParam
                                | TypeKind::GenericInstance
                        );
                    if carrier_compatible {
                        infer_generic_bindings_bounded(
                            pool,
                            generic_parameters,
                            owner_symbol,
                            formal_carrier,
                            actual,
                            bindings,
                            depth + 1,
                        );
                        if let ClassifiedModality::Param(param_symbol) = formal_modality
                            && generic_parameters.is_owner_param_symbol(owner_symbol, param_symbol)
                            && !bindings.iter().any(|&(sym, _)| sym == param_symbol)
                            && let Some(public_type) = pool.intern_secrecy_variant(false)
                        {
                            bindings.push((param_symbol, public_type));
                        }
                    }
                }
            }
        }
        TypeKind::Unit
        | TypeKind::Bool
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::Data
        | TypeKind::Reference
        | TypeKind::Slice
        | TypeKind::Array
        | TypeKind::Tuple
        | TypeKind::GenericInstance
        | TypeKind::Machine
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger
        | TypeKind::PolicyInteger
        | TypeKind::ConstInteger => {}
    }
}

#[test]
fn builtin_carriers_keep_addresses_distinct_from_counts() {
    let mut pool = super::TyperTables::new(Default::default()).type_pool;
    for spelling in ["usize", "isize"] {
        assert_eq!(builtin_type_from_name(&mut pool, spelling), None);
    }
    assert_eq!(
        builtin_type_from_name(&mut pool, "address"),
        Some(TypeId::ADDRESS)
    );
    assert_eq!(builtin_type_from_name(&mut pool, "u64"), Some(TypeId::U64));
}
