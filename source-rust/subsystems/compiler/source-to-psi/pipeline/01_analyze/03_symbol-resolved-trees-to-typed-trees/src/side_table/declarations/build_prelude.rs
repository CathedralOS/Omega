use super::*;

/// Ordinary typing builds its own indexes. Appended free machines mostly
/// read them. A backfill (for example a generic parameter) must stay local.
pub(super) struct DeclarationTable<'input, Rows: Clone>(pub(super) std::borrow::Cow<'input, Rows>);

impl<Rows: Clone + Default> Default for DeclarationTable<'_, Rows> {
    fn default() -> Self {
        Self(std::borrow::Cow::Owned(Rows::default()))
    }
}

impl<Rows: Clone> std::ops::Deref for DeclarationTable<'_, Rows> {
    type Target = Rows;

    fn deref(&self) -> &Rows {
        &self.0
    }
}

impl<Rows: Clone> std::ops::DerefMut for DeclarationTable<'_, Rows> {
    fn deref_mut(&mut self) -> &mut Rows {
        self.0.to_mut()
    }
}

/// Slice-backed counterpart to [`DeclarationTable`]. Ordinary typing builds
/// its own `Vec<Row>`; appended Build bodies borrow a frozen slice without
/// copying and clone on write only if a local backfill appends.
pub(super) struct DeclarationSlice<'input, Row: Clone>(pub(super) std::borrow::Cow<'input, [Row]>);

impl<Row: Clone> Default for DeclarationSlice<'_, Row> {
    fn default() -> Self {
        Self(std::borrow::Cow::Owned(Vec::new()))
    }
}

impl<'input, Row: Clone> DeclarationSlice<'input, Row> {
    pub(super) fn from_owned(rows: Vec<Row>) -> Self {
        Self(std::borrow::Cow::Owned(rows))
    }

    pub(super) fn from_borrowed(rows: &'input [Row]) -> Self {
        Self(std::borrow::Cow::Borrowed(rows))
    }

    pub(super) fn to_arc(&self) -> std::sync::Arc<[Row]> {
        std::sync::Arc::from(self.0.as_ref())
    }

    pub(super) fn push(&mut self, row: Row) {
        self.0.to_mut().push(row);
    }

    pub(super) fn resize(&mut self, new_len: usize, value: Row) {
        self.0.to_mut().resize(new_len, value);
    }

    pub(super) fn set(&mut self, index: usize, value: Row) {
        self.0.to_mut()[index] = value;
    }
}

impl<Row: Clone> std::ops::Deref for DeclarationSlice<'_, Row> {
    type Target = [Row];

    fn deref(&self) -> &[Row] {
        &self.0
    }
}

/// Offset + length slice into `BuildTypeDeclarations::name_pool`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct NameSpan {
    start: u32,
    len: u32,
}

impl NameSpan {
    #[inline]
    fn slice(self, pool: &str) -> &str {
        let start = self.start as usize;
        &pool[start..start + self.len as usize]
    }
}

fn intern_name<'input>(
    bytes: &mut String,
    interned: &mut FlatStrFnvMap<'input, NameSpan>,
    name: &'input str,
) -> NameSpan {
    const POOL_SCOPE: u32 = 0;
    if let Some(&span) = interned.get(POOL_SCOPE, name) {
        return span;
    }
    let start = u32::try_from(bytes.len()).expect("build prelude name pool overflow");
    let len = u32::try_from(name.len()).expect("build prelude name length overflow");
    bytes.push_str(name);
    let span = NameSpan { start, len };
    interned.insert(POOL_SCOPE, name, span);
    span
}

/// Keep the usual flat hash table for fresh names. Appending to an installed
/// namespace shadows a frozen entry only in this typer, including updates to
/// the collision sentinel for ambiguous names.
#[derive(Clone)]
pub(super) struct DeclarationNames<'input, Value: Clone> {
    local: std::borrow::Cow<'input, FlatStrFnvMap<'input, Value>>,
    installed: &'input [(u32, NameSpan, Value)],
    installed_pool: &'input str,
}

impl<'input, Value: Copy> DeclarationNames<'input, Value> {
    pub(super) fn new() -> Self {
        Self {
            local: std::borrow::Cow::Owned(FlatStrFnvMap::new()),
            installed: &[],
            installed_pool: "",
        }
    }

    pub(super) fn borrow_names(&self) -> DeclarationNames<'_, Value> {
        DeclarationNames {
            local: std::borrow::Cow::Borrowed(&self.local),
            installed: self.installed,
            installed_pool: self.installed_pool,
        }
    }
    fn freeze(
        &self,
        bytes: &mut String,
        interned: &mut FlatStrFnvMap<'input, NameSpan>,
    ) -> std::sync::Arc<[(u32, NameSpan, Value)]> {
        debug_assert!(self.installed.is_empty());
        let mut names = self
            .local
            .iter()
            .map(|&(scope, name, value)| (scope, intern_name(bytes, interned, name), value))
            .collect::<Vec<_>>();
        names.sort_unstable_by(|left, right| {
            (left.0, left.1.slice(bytes)).cmp(&(right.0, right.1.slice(bytes)))
        });
        std::sync::Arc::from(names)
    }

    fn installed_entry(&self, scope: u32, name: &str) -> Option<&'input (u32, NameSpan, Value)> {
        let pool = self.installed_pool;
        let slot = self
            .installed
            .binary_search_by(|entry| (entry.0, entry.1.slice(pool)).cmp(&(scope, name)))
            .ok()?;
        self.installed.get(slot)
    }

    pub(super) fn get(&self, scope: u32, name: &str) -> Option<&Value> {
        self.local
            .get(scope, name)
            .or_else(|| self.installed_entry(scope, name).map(|entry| &entry.2))
    }

    pub(super) fn contains_key(&self, scope: u32, name: &str) -> bool {
        self.get(scope, name).is_some()
    }

    pub(super) fn get_mut(&mut self, scope: u32, name: &str) -> Option<&mut Value> {
        if !self.installed.is_empty() && !self.local.contains_key(scope, name) {
            let entry = self.installed_entry(scope, name)?;
            self.local
                .to_mut()
                .insert(scope, entry.1.slice(self.installed_pool), entry.2);
        }
        self.local.to_mut().get_mut(scope, name)
    }

    pub(super) fn insert(&mut self, scope: u32, name: &'input str, value: Value) {
        self.local.to_mut().insert(scope, name, value);
    }
}

impl<Name> FieldDeclaration<Name> {
    fn map_name<'name, Output>(
        &'name self,
        mut map: impl FnMut(&'name Name) -> Output,
    ) -> FieldDeclaration<Output> {
        FieldDeclaration {
            field_name: map(&self.field_name),
            owner_symbol: self.owner_symbol,
            field_index: self.field_index,
            field_type: self.field_type,
            field_type_ref: self.field_type_ref,
            is_mathematical_evidence: self.is_mathematical_evidence,
        }
    }
}

impl<Name> VariantDeclaration<Name> {
    fn map_names<'name, Output>(
        &'name self,
        mut map: impl FnMut(&'name Name) -> Output,
    ) -> VariantDeclaration<Output> {
        VariantDeclaration {
            owner_symbol: self.owner_symbol,
            variant_name: map(&self.variant_name),
            fields: self
                .fields
                .iter()
                .map(|field| PayloadDeclaration {
                    field_name: map(&field.field_name),
                    field_type_ref: field.field_type_ref,
                    field_index: field.field_index,
                    field_type: field.field_type,
                    is_mathematical_evidence: field.is_mathematical_evidence,
                })
                .collect(),
        }
    }
}

/// Capture at the declaration/body boundary. No local scope, inference
/// scratch, diagnostics or user syntax can enter the installed index.
pub struct BuildTypeDeclarations {
    name_pool: std::sync::Arc<str>,
    names: std::sync::Arc<[(u32, NameSpan)]>,
    fields: std::sync::Arc<[FieldDeclaration<NameSpan>]>,
    variants: std::sync::Arc<[VariantDeclaration<NameSpan>]>,
    machines: std::sync::Arc<[(u32, Option<SymbolId>, TypeId)]>,
    data_symbols_by_name: std::sync::Arc<[(u32, NameSpan, Option<u32>)]>,
    data_symbols_by_source_name: std::sync::Arc<[(u32, NameSpan, Option<u32>)]>,
    data_field_by_name: std::sync::Arc<[(u32, NameSpan, NamedField)]>,
    data_variant_by_name: std::sync::Arc<[(u32, NameSpan, usize)]>,
    root_by_symbol: std::sync::Arc<[ItemHandle]>,
    domains_by_source: PublicDomains,
    all_domain_items: std::sync::Arc<[ItemHandle]>,
    type_alias_items: std::sync::Arc<[ItemHandle]>,
    empty_data: std::sync::Arc<[TypeId]>,
    data_sources: FlatFnvMap<u32, SourceId>,
    machine_satisfies: std::sync::Arc<
        [(
            SymbolId,
            SymbolId,
            std::sync::Arc<str>,
            std::sync::Arc<[TypeId]>,
            CallbackLifetimes,
        )],
    >,
    callback_applications: std::sync::Arc<[(TypeReferenceHandle, std::sync::Arc<[TypeId]>)]>,
    const_param_callable_requirements: std::sync::Arc<
        [(
            u32,
            u32,
            typed_trees::side_table::TraitMethodId,
            std::sync::Arc<[TypeId]>,
        )],
    >,
    data_field_by_position: FlatFnvMap<(u32, u32), usize>,
    data_variant_by_ordinal: FlatFnvMap<(u32, u32), usize>,
    data_variant_counts: FlatFnvMap<u32, u32>,
    generic_params: generics::GenericParameters,
    type_aliases: FlatFnvMap<u32, TypeReferenceHandle>,
    boolean_family: Option<SymbolId>,
    positive_widths: FlatFnvMap<u32, u32>,
    conformance_owners: std::sync::Arc<[u32]>,
    attached_methods: AttachedMethods,
    trait_schemas: std::sync::Arc<[TraitSchemaEntry]>,
    trait_schema_by_symbol: FlatFnvMap<u32, usize>,
    conformance_keys: std::sync::Arc<[ConformanceKeyEntry]>,
    conformance_member_types: std::sync::Arc<[ConformanceMethod]>,
    conformance_identities: FlatFnvMap<u32, ConformanceValueIdentity>,
    domain_carrier_types: FlatFnvMap<u32, TypeId>,
    domain_index_param_symbols: FlatFnvMap<u32, std::sync::Arc<[Option<u32>]>>,
    owner_lifetime_counts: FlatFnvMap<u32, u32>,
    const_values_by_symbol: std::sync::Arc<[Option<u64>]>,
    const_symbols: std::sync::Arc<[bool]>,
    top_level_machine_by_symbol: FlatFnvMap<u32, usize>,
    operator_machines: std::sync::Arc<[OperatorMachine]>,
    callback_generic_owners: FlatFnvMap<(u32, u32), u32>,
}

impl BuildTypeDeclarations {
    fn capture(typer: &SideTableTyper<'_>) -> Option<Self> {
        if !typer.typed.is_ok()
            || !typer.inferred_constants.is_empty()
            || typer.pending_data_implementations.is_some()
            || typer.pending_generic_storage_checks.is_some()
        {
            return None;
        }
        // Nested machines and overloads need their own declaration slot.
        // A root lookup by symbol does not uniquely identify that item.
        let machines = typer
            .top_level_machines
            .iter()
            .map(|entry| Some((entry.item_slot?, entry.symbol, entry.signature)))
            .collect::<Option<std::sync::Arc<[_]>>>()?;
        let mut pool_bytes = String::new();
        let mut pool_interned = FlatStrFnvMap::new();
        let names = typer
            .data_names
            .iter()
            .map(|&(symbol, name)| {
                (
                    symbol,
                    intern_name(&mut pool_bytes, &mut pool_interned, name),
                )
            })
            .collect();
        let fields = typer
            .data_fields
            .iter()
            .map(|field| {
                field.map_name(|name| intern_name(&mut pool_bytes, &mut pool_interned, name))
            })
            .collect();
        let variants = typer
            .data_variants
            .iter()
            .map(|variant| {
                variant.map_names(|name| intern_name(&mut pool_bytes, &mut pool_interned, name))
            })
            .collect();
        let data_symbols_by_name = typer
            .data_symbols_by_name
            .freeze(&mut pool_bytes, &mut pool_interned);
        let data_symbols_by_source_name = typer
            .data_symbols_by_source_name
            .freeze(&mut pool_bytes, &mut pool_interned);
        let data_field_by_name = typer
            .data_field_by_name
            .freeze(&mut pool_bytes, &mut pool_interned);
        let data_variant_by_name = typer
            .data_variant_by_name
            .freeze(&mut pool_bytes, &mut pool_interned);
        Some(Self {
            name_pool: std::sync::Arc::from(pool_bytes),
            machines,
            names,
            fields,
            variants,
            data_symbols_by_name,
            data_symbols_by_source_name,
            data_field_by_name,
            data_variant_by_name,
            root_by_symbol: std::sync::Arc::from(typer.root_by_symbol.as_slice()),
            domains_by_source: typer.domains_by_source.clone(),
            all_domain_items: typer.all_domain_items.to_arc(),
            type_alias_items: typer.type_alias_items.to_arc(),
            empty_data: typer.empty_data.to_arc(),
            data_sources: typer.data_sources.clone(),
            machine_satisfies: typer.machine_satisfies.to_arc(),
            callback_applications: typer.callback_applications.to_arc(),
            const_param_callable_requirements: typer.const_param_callable_requirements.to_arc(),
            data_field_by_position: typer.data_field_by_position.clone(),
            data_variant_by_ordinal: typer.data_variant_by_ordinal.clone(),
            data_variant_counts: typer.data_variant_counts.clone(),
            generic_params: typer.generic_params.clone(),
            type_aliases: typer.type_aliases.clone(),
            boolean_family: typer.boolean_family,
            positive_widths: typer.positive_widths.clone(),
            conformance_owners: typer.conformance_owners.to_arc(),
            attached_methods: typer.attached_methods.clone(),
            trait_schemas: typer.trait_schemas.to_arc(),
            trait_schema_by_symbol: typer.trait_schema_by_symbol.clone(),
            conformance_keys: typer.conformance_keys.to_arc(),
            conformance_member_types: typer.conformance_member_types.to_arc(),
            conformance_identities: typer.conformance_identities.clone(),
            domain_carrier_types: typer.domain_carrier_types.clone(),
            domain_index_param_symbols: typer.domain_index_param_symbols.clone(),
            owner_lifetime_counts: typer.owner_lifetime_counts.clone(),
            const_values_by_symbol: typer.const_values_by_symbol.to_arc(),
            const_symbols: std::sync::Arc::from(typer.const_symbols.as_slice()),
            top_level_machine_by_symbol: typer.top_level_machine_by_symbol.clone(),
            operator_machines: std::sync::Arc::from(typer.operator_machines.as_slice()),
            callback_generic_owners: typer.callback_generic_owners.clone(),
        })
    }

    fn install<'input>(&'input self, typer: &mut SideTableTyper<'input>) -> Option<()> {
        let pool: &'input str = &self.name_pool;
        typer.data_names = DeclarationTable(std::borrow::Cow::Owned(FlatFnvMap::with_capacity(
            self.names.len(),
        )));
        for &(symbol, name) in self.names.iter() {
            typer.data_names.insert(symbol, name.slice(pool));
        }
        typer.data_fields = DeclarationTable(std::borrow::Cow::Owned(
            self.fields
                .iter()
                .map(|field| field.map_name(|name| name.slice(pool)))
                .collect(),
        ));
        typer.data_variants = DeclarationTable(std::borrow::Cow::Owned(
            self.variants
                .iter()
                .map(|variant| variant.map_names(|name| name.slice(pool)))
                .collect(),
        ));
        typer.top_level_machines.reserve(self.machines.len());
        for &(slot, symbol, signature) in self.machines.iter() {
            let handle = typer.dense_index.items.handle_at(slot as usize)?;
            let Item::Machine(declaration) = typer.ast.root_item(handle) else {
                return None;
            };
            typer.top_level_machines.push(RegisteredMachine {
                declaration,
                item_slot: Some(slot),
                symbol,
                signature,
            });
        }
        typer.data_symbols_by_name.installed = &self.data_symbols_by_name;
        typer.data_symbols_by_name.installed_pool = pool;
        typer.data_symbols_by_source_name.installed = &self.data_symbols_by_source_name;
        typer.data_symbols_by_source_name.installed_pool = pool;
        typer.data_field_by_name.installed = &self.data_field_by_name;
        typer.data_field_by_name.installed_pool = pool;
        typer.data_variant_by_name.installed = &self.data_variant_by_name;
        typer.data_variant_by_name.installed_pool = pool;
        typer.root_by_symbol =
            DeclarationTable(std::borrow::Cow::Owned(self.root_by_symbol.to_vec()));
        typer.domains_by_source =
            DeclarationTable(std::borrow::Cow::Borrowed(&self.domains_by_source));
        typer.all_domain_items = DeclarationSlice::from_borrowed(&self.all_domain_items);
        typer.type_alias_items = DeclarationSlice::from_borrowed(&self.type_alias_items);
        typer.empty_data = DeclarationSlice::from_borrowed(&self.empty_data);
        typer.data_sources = DeclarationTable(std::borrow::Cow::Borrowed(&self.data_sources));
        typer.machine_satisfies = DeclarationSlice::from_borrowed(&self.machine_satisfies);
        typer.callback_applications = DeclarationSlice::from_borrowed(&self.callback_applications);
        typer.const_param_callable_requirements =
            DeclarationSlice::from_borrowed(&self.const_param_callable_requirements);
        typer.data_field_by_position =
            DeclarationTable(std::borrow::Cow::Borrowed(&self.data_field_by_position));
        typer.data_variant_by_ordinal =
            DeclarationTable(std::borrow::Cow::Borrowed(&self.data_variant_by_ordinal));
        typer.data_variant_counts =
            DeclarationTable(std::borrow::Cow::Borrowed(&self.data_variant_counts));
        typer.generic_params = DeclarationTable(std::borrow::Cow::Borrowed(&self.generic_params));
        typer.type_aliases = DeclarationTable(std::borrow::Cow::Borrowed(&self.type_aliases));
        typer.boolean_family = self.boolean_family;
        typer.positive_widths = DeclarationTable(std::borrow::Cow::Borrowed(&self.positive_widths));
        typer.conformance_owners = DeclarationSlice::from_borrowed(&self.conformance_owners);
        typer.attached_methods =
            DeclarationTable(std::borrow::Cow::Borrowed(&self.attached_methods));
        typer.trait_schemas = DeclarationSlice::from_borrowed(&self.trait_schemas);
        typer.trait_schema_by_symbol =
            DeclarationTable(std::borrow::Cow::Borrowed(&self.trait_schema_by_symbol));
        typer.conformance_keys = DeclarationSlice::from_borrowed(&self.conformance_keys);
        typer.conformance_member_types =
            DeclarationSlice::from_borrowed(&self.conformance_member_types);
        typer.conformance_identities =
            DeclarationTable(std::borrow::Cow::Borrowed(&self.conformance_identities));
        typer.domain_carrier_types =
            DeclarationTable(std::borrow::Cow::Borrowed(&self.domain_carrier_types));
        typer.domain_index_param_symbols =
            DeclarationTable(std::borrow::Cow::Borrowed(&self.domain_index_param_symbols));
        typer.owner_lifetime_counts =
            DeclarationTable(std::borrow::Cow::Owned(self.owner_lifetime_counts.clone()));
        typer.const_values_by_symbol =
            DeclarationSlice::from_borrowed(&self.const_values_by_symbol);
        typer.const_symbols =
            DeclarationTable(std::borrow::Cow::Owned(self.const_symbols.to_vec()));
        typer.top_level_machine_by_symbol = DeclarationTable(std::borrow::Cow::Owned(
            self.top_level_machine_by_symbol.clone(),
        ));
        typer.operator_machines =
            DeclarationTable(std::borrow::Cow::Owned(self.operator_machines.to_vec()));
        typer.callback_generic_owners =
            DeclarationTable(std::borrow::Cow::Borrowed(&self.callback_generic_owners));
        Some(())
    }
}

impl TypedSyntaxProgram {
    pub fn type_build_prelude(
        program: ResolvedSyntaxProgram,
    ) -> (Self, Option<BuildTypeDeclarations>) {
        let mut declarations = None;
        let typed = Self::type_program(program, |typer| {
            declarations = BuildTypeDeclarations::capture(typer)
        });
        (typed, declarations)
    }

    pub fn append_build_entry(
        program: ResolvedSyntaxProgram,
        declarations: &BuildTypeDeclarations,
        mut typed: TypedSideTable,
        first_root: usize,
    ) -> Option<Self> {
        let ResolvedSyntaxProgram {
            ast,
            dense_index,
            side_table: resolved,
        } = program;
        let suffix = &ast.roots.items[first_root..];
        let counts = compute_side_table_counts(&dense_index, &resolved);
        // A shorter script still needs exact column lengths. A recycled
        // column contains only the installed slots followed by zeroes.
        let resize = |table: &mut typed_trees::side_table::DenseU32Table, size: usize| {
            if table.len() > size {
                let mut shortened = typed_trees::side_table::DenseU32Table::new(size);
                for (slot, &value) in table.as_slice()[..size].iter().enumerate() {
                    shortened.set_raw(slot as u32, value);
                }
                *table = shortened;
            } else {
                table.ensure_slot_capacity(size);
            }
        };
        resize(&mut typed.expr_types, counts.expression_count);
        resize(&mut typed.local_types, counts.statement_count);
        resize(&mut typed.type_ref_types, counts.type_reference_count);
        resize(&mut typed.item_types, counts.item_count);
        resize(
            &mut typed.symbol_types,
            counts.symbol_count.max(declarations.const_symbols.len()),
        );
        typed.sym_storage_usage.resize(counts.symbol_count, 0);
        typed.expr_meaning_kinds.resize(counts.expression_count, 0);
        typed.expr_result_routes.resize(counts.expression_count, 0);
        let mut typer = empty_typer(&ast, &dense_index, &resolved, typed);
        declarations.install(&mut typer)?;
        typer.const_symbols.resize(counts.symbol_count, false);
        // Appended modules cannot declare constants. Lookups beyond the
        // installed values already return None.
        typer.register_declaration_types(Some(suffix));
        for &handle in suffix {
            if let Item::Machine(machine) = ast.root_item(handle) {
                let symbol = resolved.item_symbol(&dense_index, handle)?;
                let slot = symbol.zero_based_index();
                if slot >= typer.root_by_symbol.len() {
                    typer.root_by_symbol.resize(slot + 1, ItemHandle::invalid());
                }
                typer.root_by_symbol[slot] = handle;
                typer.type_machine_declaration(
                    machine,
                    Some(symbol),
                    dense_index.item_slot(handle),
                );
            }
        }
        for &handle in suffix {
            if let Item::Machine(machine) = ast.root_item(handle) {
                typer.type_machine_body(machine, resolved.item_symbol(&dense_index, handle));
            }
        }
        if !typer.typed.is_ok()
            || !typer.pending_selection_checks.is_empty()
            || !typer.pending_operational_refinement_checks.is_empty()
        {
            return None;
        }
        Some(Self {
            typed: typer.typed.finish(),
            refusal_messages: typer.refusal_messages,
            ast,
            dense_index,
            resolved,
        })
    }
}
