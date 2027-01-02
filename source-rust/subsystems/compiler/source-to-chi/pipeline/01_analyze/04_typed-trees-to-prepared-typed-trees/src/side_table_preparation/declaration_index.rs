use super::*;

// =============================================================================
// Shared borrowed context structs for Stage 04 preparation helpers
// =============================================================================

#[derive(Clone, Copy)]
pub(super) struct PreparationInputs<'a> {
    pub(super) syntax: &'a SyntaxTrees,
    pub(super) dense_index: &'a DenseSyntaxIndex,
    pub(super) resolved: &'a ResolvedSideTable,
    pub(super) typed: &'a TypedSideTable,
}

#[derive(Clone, Copy)]
pub(super) struct IndexedPreparationInputs<'a> {
    pub(super) syntax: &'a SyntaxTrees,
    pub(super) dense_index: &'a DenseSyntaxIndex,
    pub(super) resolved: &'a ResolvedSideTable,
    pub(super) typed: &'a TypedSideTable,
    pub(super) index: &'a DeclarationIndex,
}

impl<'a> PreparationInputs<'a> {
    pub(super) fn with_index(self, index: &'a DeclarationIndex) -> IndexedPreparationInputs<'a> {
        IndexedPreparationInputs {
            syntax: self.syntax,
            dense_index: self.dense_index,
            resolved: self.resolved,
            typed: self.typed,
            index,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct ConstEvalContext<'a> {
    pub(super) require_const: bool,
    pub(super) owner_symbol_id: u32,
    pub(super) spec_const_env: &'a [(SymbolId, ConstValueId)],
}

#[derive(Clone, Copy)]
pub(super) struct ConstDiagnosticSite {
    pub(super) span_start: u64,
    pub(super) span_end: u64,
    pub(super) owner_symbol_id: u32,
    pub(super) require_const: bool,
}

#[derive(Clone, Copy)]
pub(super) struct BinaryConstOperation {
    pub(super) operator: BinaryOperator,
    pub(super) policy: ArithmeticDomain,
    pub(super) negation: bool,
    pub(super) bit_width: Option<u32>,
    pub(super) untyped_division: bool,
}

#[derive(Clone, Copy)]
pub(super) struct StaticCallArguments<'a> {
    pub(super) arguments: &'a [StaticMachineArgument],
    pub(super) call_slot: Option<u32>,
}

#[derive(Clone, Copy)]
pub(super) struct ActiveSpecializationScope<'a> {
    pub(super) caller_type_params: &'a [TypeParameter],
    pub(super) active_spec_args: &'a [u32],
    pub(super) spec_const_env: &'a [(SymbolId, ConstValueId)],
    pub(super) owner_symbol_id: u32,
}

// =============================================================================
// Read-only declaration index (flat sorted Vecs, zero HashMap/BTreeMap)
// =============================================================================

#[derive(Debug, Clone, Copy)]
pub(super) struct ConstDeclRecord {
    pub(super) symbol_id: u32,
    pub(super) item: ItemHandle,
    pub(super) initializer: ExpressionHandle,
}

#[derive(Debug, Clone, Copy)]
pub(super) enum MachineBodySource {
    RootItem(ItemHandle),
    TraitDefault {
        trait_item: ItemHandle,
        signature: syntax_trees::item::StateSignatureHandle,
        header: usize,
    },
    ConformanceMember {
        conformance_item: ItemHandle,
        member_index: usize,
    },
    MathematicalEquation {
        definition: syntax_trees::item::MathematicalDefinitionHandle,
        header: usize,
    },
}

#[derive(Debug, Clone, Copy)]
pub(super) struct MachineTemplateRecord {
    pub(super) symbol_id: u32,
    pub(super) declaration_index: u32,
    pub(super) body_source: MachineBodySource,
    pub(super) is_nested: bool,
    pub(super) is_bodyless: bool,
    pub(super) generic_param_count: usize,
    pub(super) enclosing_generic_param_count: usize,
    pub(super) enclosing_type_params_start: u32,
    pub(super) monomorphic_spec_id: Option<SpecId>,
}

#[derive(Debug, Clone, Copy)]
pub(super) struct ConformanceMethodRecord {
    pub(super) method_symbol_id: u32,
    pub(super) conformance_symbol_id: u32,
    pub(super) receiver_type_id: u32,
    pub(super) conformance_item: ItemHandle,
    pub(super) member_index: usize,
}

#[derive(Debug, Default)]
pub(super) struct DeclarationIndex {
    // Appended Build scripts add only free machines and references. All
    // nominal declarations, constants and conformance members remain here.
    installed: Option<std::sync::Arc<DeclarationIndex>>,
    // Sorted by (resolved symbol, source order). A symbol can have multiple
    // roots, and some lookups select the first root of a particular kind.
    roots_by_symbol: Vec<(u32, u32)>,
    // Sparse source-order lanes for phases that depend on earlier preparation.
    pub(super) provider_roots: arena::Arena<(ItemHandle, Option<SymbolId>)>,
    pub(super) conformances: arena::Arena<(ItemHandle, Option<SymbolId>)>,
    pub(super) domains: arena::Arena<(ItemHandle, Option<SymbolId>)>,
    pub(super) aliases: arena::Arena<ItemHandle>,
    // Source-local aliases in root order, including declarations without a symbol.
    aliases_by_source: Vec<(usize, u32)>,
    pub(super) consts: Vec<ConstDeclRecord>,
    pub(super) machines: Vec<MachineTemplateRecord>,
    // Flat power-of-two open-addressed index (`0 = empty`, `1..=N = 1-based slot in `machines`).
    machine_index: Vec<u32>,
    // A contiguous symbol interval needs no buckets. Sparse and synthesized
    // symbols use the open-addressed index without sizing it to the largest ID.
    first_contiguous_symbol: Option<u32>,
    pub(super) default_headers: Vec<Machine>,
    pub(super) enclosing_type_params: Vec<TypeParameter>,
    pub(super) conformance_methods: Vec<ConformanceMethodRecord>,
    pub(super) data_items: Vec<(u32, ItemHandle)>,
    pub(super) trait_items: Vec<(u32, ItemHandle)>,
    pub(super) fixed_array_extent_calls: Vec<ExpressionHandle>,
    pub(super) atomic_type_symbols: Vec<u32>,
}

/// Deterministic high-bit namespace tag for synthesized conformance-member machine IDs
/// that do not carry their own root `ItemHandle` symbol.
#[inline]
pub(super) fn synthesized_conformance_method_symbol(
    conformance_symbol_id: u32,
    member_index: usize,
) -> u32 {
    prepared_source::side_table::encode_conformance_method_symbol(
        conformance_symbol_id,
        member_index,
    )
}

pub(super) fn conformance_member_machine(
    syntax: &SyntaxTrees,
    conformance_item: ItemHandle,
    member_index: usize,
) -> Option<&Machine> {
    let Item::Conformance(conformance) = syntax.items.item(conformance_item) else {
        return None;
    };
    let member = syntax
        .items
        .conformance_members(conformance.members)
        .get(member_index)?;
    match member {
        ConformanceMember::Machine(machine)
        | ConformanceMember::TraitDefault { machine, .. }
        | ConformanceMember::Synthesized(machine) => Some(machine),
        ConformanceMember::Selection { .. } => None,
    }
}

impl DeclarationIndex {
    pub(super) fn build(
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        typed: &TypedSideTable,
    ) -> Self {
        let inputs = PreparationInputs {
            syntax,
            dense_index,
            resolved,
            typed,
        };
        let root_count = syntax.roots.items.len();
        let mut index = Self {
            roots_by_symbol: Vec::with_capacity(root_count),
            machines: Vec::with_capacity(root_count),
            ..Self::default()
        };
        for (ordinal, &item_handle) in syntax.roots.items.iter().enumerate() {
            let ordinal = u32::try_from(ordinal).expect("root ordinal exceeds u32");
            index.index_item(inputs, item_handle, Some(ordinal), 0..0);
        }
        index.roots_by_symbol.sort_unstable();
        index.aliases_by_source.sort_unstable();
        for (type_ref_handle, node) in syntax.type_references.iter_type_references() {
            index.index_type(syntax, dense_index, resolved, type_ref_handle, node);
        }
        index
            .trait_items
            .sort_unstable_by_key(|&(symbol_id, _)| symbol_id);
        let has_trait_defaults = !typed.trait_default_calls.is_empty()
            || !typed.inherited_conformance_defaults.is_empty();
        let mut occupied_methods = arena::FlatFnvMap::new();
        if has_trait_defaults {
            // Defaults occupy the synthesized method namespace. The final
            // machine index is built only after all headers are present.
            for machine in &index.machines {
                if prepared_source::side_table::decode_conformance_method_symbol(machine.symbol_id)
                    .is_some()
                {
                    occupied_methods.insert(machine.symbol_id, ());
                }
            }
        }
        for call in typed
            .trait_default_calls
            .iter()
            .chain(&typed.inherited_conformance_defaults)
        {
            let symbol_id = synthesized_conformance_method_symbol(
                call.conformance_symbol,
                call.member_index as usize,
            );
            if prepared_source::side_table::decode_conformance_method_symbol(symbol_id)
                != Some((call.conformance_symbol, call.member_index as usize))
                || occupied_methods.contains_key(symbol_id)
            {
                continue;
            }
            let Some(application) = typed.type_pool.row(call.trait_application) else {
                continue;
            };
            let Some(trait_item) = index.trait_by_symbol(application.data_first) else {
                continue;
            };
            let Item::Trait(definition) = syntax.items.item(trait_item) else {
                continue;
            };
            let Some(&signature) = syntax
                .items
                .state_signatures(definition.machines)
                .get(call.signature_index as usize)
            else {
                continue;
            };
            let declaration = syntax.items.state_signature(signature);
            let Some(body) = declaration.default_body else {
                continue;
            };
            let Some(declaration_index) = dense_index.item_slot(trait_item) else {
                continue;
            };
            let header = index.default_headers.len();
            index.default_headers.push(Machine {
                name: declaration.name.clone(),
                type_parameters: declaration.type_parameters,
                nested_machines: body.nested_machines,
                ..Machine::default()
            });
            let trait_parameters = syntax.items.type_parameters(definition.type_parameters);
            let method_parameters = syntax.items.type_parameters(declaration.type_parameters);
            occupied_methods.insert(symbol_id, ());
            index.machines.push(MachineTemplateRecord {
                symbol_id,
                declaration_index,
                body_source: MachineBodySource::TraitDefault {
                    trait_item,
                    signature,
                    header,
                },
                is_nested: true,
                is_bodyless: false,
                generic_param_count: trait_parameters.len() + method_parameters.len(),
                enclosing_generic_param_count: 0,
                enclosing_type_params_start: 0,
                monomorphic_spec_id: None,
            });
            let conformance_item = index
                .roots_for_symbol(syntax, call.conformance_symbol)
                .next();
            if let Some(conformance_item) = conformance_item
                && let Item::Conformance(conformance) = syntax.items.item(conformance_item)
            {
                let receiver_type_id = syntax
                    .type_references
                    .type_reference_handles(conformance.trait_arguments)
                    .first()
                    .and_then(|&type_ref| dense_index.type_reference_slot(type_ref))
                    .and_then(|slot| typed.type_reference_type(slot))
                    .map_or(NONE_SENTINEL, |type_id| type_id.raw());
                index.conformance_methods.push(ConformanceMethodRecord {
                    method_symbol_id: symbol_id,
                    conformance_symbol_id: call.conformance_symbol,
                    receiver_type_id,
                    conformance_item,
                    member_index: call.member_index as usize,
                });
            }
            if !body.nested_machines.is_empty() {
                let start = index.enclosing_type_params.len();
                index
                    .enclosing_type_params
                    .extend_from_slice(trait_parameters);
                index
                    .enclosing_type_params
                    .extend_from_slice(method_parameters);
                let end = index.enclosing_type_params.len();
                for nested in body.nested_machines.handles() {
                    index.index_item(inputs, nested, None, start..end);
                }
            }
        }
        for &(symbol, def_handle) in &resolved.mathematical_definitions {
            let definition = syntax.root_mathematical_definition(def_handle);
            let syntax_trees::item::MathematicalDefinitionBody::Definition(body_expr) =
                definition.body
            else {
                continue;
            };
            if !body_expr.is_valid() {
                continue;
            }
            let header = index.default_headers.len();
            index.default_headers.push(Machine {
                name: definition.name.clone(),
                attached_data: definition.attached_data.clone(),
                spelling: definition.spelling,
                is_public: definition.is_public,
                lifetime_parameters: definition.lifetime_parameters.clone(),
                type_parameters: definition.type_parameters,
                satisfies: definition.satisfies,
                terminates_guarantee: true,
                ranking_subjects: definition.ranking_subjects,
                ranking_view: definition.ranking_view,
                ranking_view_arguments: definition.ranking_view_arguments,
                declares_no_crash_route: true,
                contracts: definition.contracts,
                ..Machine::default()
            });
            let generic_param_count = syntax
                .items
                .type_parameters(definition.type_parameters)
                .len();
            index.machines.push(MachineTemplateRecord {
                symbol_id: symbol.raw(),
                declaration_index: NONE_SENTINEL,
                body_source: MachineBodySource::MathematicalEquation {
                    definition: def_handle,
                    header,
                },
                is_nested: false,
                is_bodyless: false,
                generic_param_count,
                enclosing_generic_param_count: 0,
                enclosing_type_params_start: 0,
                monomorphic_spec_id: None,
            });
        }
        index.consts.sort_unstable_by_key(|record| record.symbol_id);
        index
            .machines
            .sort_unstable_by_key(|record| record.symbol_id);
        index.rebuild_machine_index();
        index.conformance_methods.sort_unstable_by_key(|record| {
            (
                record.receiver_type_id,
                record.conformance_symbol_id,
                record.member_index,
            )
        });
        index
            .data_items
            .sort_unstable_by_key(|&(symbol_id, _)| symbol_id);
        index.atomic_type_symbols.sort_unstable();
        index.atomic_type_symbols.dedup();
        index
    }

    pub(super) fn catalog(&self) -> &Self {
        self.installed.as_deref().unwrap_or(self)
    }

    fn index_type(
        &mut self,
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        type_ref_handle: TypeReferenceHandle,
        node: &TypeReferenceNode,
    ) {
        match node {
            TypeReferenceNode::Named(ident) => {
                if is_builtin_atomic_type_name(ident.as_str(syntax))
                    && let Some(symbol) = resolved.type_symbol(dense_index, type_ref_handle)
                {
                    self.atomic_type_symbols.push(symbol.raw());
                }
            }
            TypeReferenceNode::Generic { base_name, .. } => {
                if is_builtin_atomic_type_name(base_name.as_str(syntax))
                    && let Some(symbol) = resolved.type_symbol(dense_index, type_ref_handle)
                {
                    self.atomic_type_symbols.push(symbol.raw());
                }
            }
            TypeReferenceNode::FixedArray {
                length: FixedArrayLength::Expression(length),
                ..
            } => {
                if let TypeReferenceNode::ConstExpression(expression) =
                    syntax.type_references.type_reference(*length)
                    && matches!(
                        syntax.expressions.expression(*expression),
                        ExpressionNode::Call(_)
                    )
                {
                    self.fixed_array_extent_calls.push(*expression);
                }
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
    }

    pub(super) fn append_machines(
        installed: &std::sync::Arc<Self>,
        inputs: PreparationInputs<'_>,
        first_root: usize,
        first_reference: usize,
    ) -> Option<Self> {
        let mut index = Self {
            installed: Some(std::sync::Arc::clone(installed)),
            ..Self::default()
        };
        let syntax = inputs.syntax;
        for (ordinal, &handle) in syntax.roots.items.iter().enumerate().skip(first_root) {
            match syntax.root_item(handle) {
                Item::Use(_) => {}
                // index_item also visits nested machines. The worklist
                // checks generic and enclosing parameters on every record.
                Item::Machine(machine) if machine.type_parameters.is_empty() => {}
                Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_) => return None,
            }
            index.index_item(inputs, handle, Some(u32::try_from(ordinal).ok()?), 0..0);
        }
        let references = &inputs.dense_index.type_references;
        for slot in first_reference..references.len() {
            let handle = references.handle_at(slot)?;
            index.index_type(
                syntax,
                inputs.dense_index,
                inputs.resolved,
                handle,
                syntax.type_references.type_reference(handle),
            );
        }
        index.atomic_type_symbols.sort_unstable();
        index.roots_by_symbol.sort_unstable();
        index
            .machines
            .sort_unstable_by_key(|record| record.symbol_id);
        index.rebuild_machine_index();
        Some(index)
    }

    fn index_item(
        &mut self,
        inputs: PreparationInputs<'_>,
        item_handle: ItemHandle,
        root_ordinal: Option<u32>,
        enclosing: std::ops::Range<usize>,
    ) {
        let PreparationInputs {
            syntax,
            dense_index,
            resolved,
            typed,
        } = inputs;
        let item = syntax.items.item(item_handle);
        let symbol = resolved.item_symbol(dense_index, item_handle);
        if root_ordinal.is_some() {
            match item {
                Item::Conformance(_) => {
                    self.conformances.append((item_handle, symbol));
                    self.provider_roots.append((item_handle, symbol));
                }
                Item::Domain(_) => {
                    self.domains.append((item_handle, symbol));
                    self.provider_roots.append((item_handle, symbol));
                }
                Item::TypeAlias(_) => {
                    self.aliases.append(item_handle);
                }
                Item::Trait(_) => {
                    self.provider_roots.append((item_handle, symbol));
                }
                Item::Machine(machine) if machine.bodyless || machine.boundary => {
                    self.provider_roots.append((item_handle, symbol));
                }
                Item::Machine(_)
                | Item::Data(_)
                | Item::Const(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_) => {}
            }
        }
        let Some(item_slot) = dense_index.item_slot(item_handle) else {
            return;
        };
        let symbol_id = symbol.map_or(NONE_SENTINEL, SymbolId::raw);

        if let Some(ordinal) = root_ordinal
            && symbol_id != NONE_SENTINEL
        {
            self.roots_by_symbol.push((symbol_id, ordinal));
        }

        match item {
            Item::Data(_) => {
                if symbol_id != NONE_SENTINEL {
                    self.data_items.push((symbol_id, item_handle));
                }
            }
            Item::Trait(_) => {
                if symbol_id != NONE_SENTINEL {
                    self.trait_items.push((symbol_id, item_handle));
                }
            }
            Item::Const(constant) => {
                if symbol_id != NONE_SENTINEL {
                    self.consts.push(ConstDeclRecord {
                        symbol_id,
                        item: item_handle,
                        initializer: constant.value(),
                    });
                }
            }
            Item::Machine(machine) => {
                if typed.is_build_only_machine(item_slot) {
                    return;
                }
                let own_parameters = syntax.items.type_parameters(machine.type_parameters);
                let generic_param_count = own_parameters.len();
                if symbol_id != NONE_SENTINEL {
                    self.machines.push(MachineTemplateRecord {
                        symbol_id,
                        declaration_index: item_slot,
                        body_source: MachineBodySource::RootItem(item_handle),
                        is_nested: root_ordinal.is_none(),
                        is_bodyless: machine.bodyless || machine.boundary,
                        generic_param_count,
                        enclosing_generic_param_count: enclosing.len(),
                        enclosing_type_params_start: u32::try_from(enclosing.start)
                            .expect("enclosing parameter offset exceeds u32"),
                        monomorphic_spec_id: None,
                    });
                }
                if !machine.nested_machines.is_empty() {
                    // Siblings share one immutable capture range, including
                    // the parent's captures. Descendants append past this range.
                    let captures = if own_parameters.is_empty() {
                        enclosing
                    } else {
                        let start = self.enclosing_type_params.len();
                        self.enclosing_type_params.extend_from_within(enclosing);
                        self.enclosing_type_params.extend_from_slice(own_parameters);
                        start..self.enclosing_type_params.len()
                    };
                    for nested_handle in machine.nested_machines.handles() {
                        self.index_item(inputs, nested_handle, None, captures.clone());
                    }
                }
            }
            Item::Conformance(conformance) => {
                if symbol_id == NONE_SENTINEL {
                    return;
                }
                let receiver_type_id = syntax
                    .type_references
                    .type_reference_handles(conformance.trait_arguments)
                    .first()
                    .and_then(|&type_ref| dense_index.type_reference_slot(type_ref))
                    .and_then(|slot| typed.type_reference_type(slot))
                    .map_or(NONE_SENTINEL, |type_id| type_id.raw());
                let conf_parameters = syntax.items.type_parameters(conformance.type_parameters);
                let conformance_type_param_count = conf_parameters.len();

                for (member_index, member) in syntax
                    .items
                    .conformance_members(conformance.members)
                    .iter()
                    .enumerate()
                {
                    let machine = match member {
                        ConformanceMember::Machine(machine)
                        | ConformanceMember::TraitDefault { machine, .. }
                        | ConformanceMember::Synthesized(machine) => machine,
                        ConformanceMember::Selection { .. } => continue,
                    };
                    let method_symbol_id = resolved
                        .conformance_member_symbol(symbol_id, member_index)
                        .map_or_else(
                            || synthesized_conformance_method_symbol(symbol_id, member_index),
                            |member| member.raw(),
                        );
                    let method_parameters = syntax.items.type_parameters(machine.type_parameters);
                    let method_param_count = method_parameters.len();
                    self.machines.push(MachineTemplateRecord {
                        symbol_id: method_symbol_id,
                        declaration_index: item_slot,
                        body_source: MachineBodySource::ConformanceMember {
                            conformance_item: item_handle,
                            member_index,
                        },
                        is_nested: true,
                        is_bodyless: machine.bodyless || machine.boundary,
                        generic_param_count: conformance_type_param_count + method_param_count,
                        enclosing_generic_param_count: 0,
                        enclosing_type_params_start: 0,
                        monomorphic_spec_id: None,
                    });
                    if !machine.nested_machines.is_empty() {
                        let start = self.enclosing_type_params.len();
                        self.enclosing_type_params
                            .extend_from_slice(conf_parameters);
                        self.enclosing_type_params
                            .extend_from_slice(method_parameters);
                        let end = self.enclosing_type_params.len();
                        for nested_handle in machine.nested_machines.handles() {
                            self.index_item(inputs, nested_handle, None, start..end);
                        }
                    }
                    self.conformance_methods.push(ConformanceMethodRecord {
                        method_symbol_id,
                        conformance_symbol_id: symbol_id,
                        receiver_type_id,
                        conformance_item: item_handle,
                        member_index,
                    });
                }
            }
            Item::TypeAlias(alias) => {
                if let Some(ordinal) = root_ordinal
                    && alias.type_parameters.is_empty()
                {
                    self.aliases_by_source
                        .push((alias.name.source_span().source_id.0, ordinal));
                }
            }
            Item::Domain(_) | Item::Measure(_) | Item::Package(_) | Item::Use(_) => {}
        }
    }

    pub(super) fn local_alias_targets<'a>(
        &'a self,
        syntax: &'a SyntaxTrees,
        name: &'a syntax_trees::identifier::Identifier,
    ) -> impl Iterator<Item = TypeReferenceHandle> + 'a {
        let source = name.source_span().source_id.0;
        let start = self
            .catalog()
            .aliases_by_source
            .partition_point(|&(key, _)| key < source);
        self.catalog().aliases_by_source[start..]
            .iter()
            .take_while(move |&&(key, _)| key == source)
            .filter_map(move |&(_, ordinal)| {
                let Item::TypeAlias(alias) = syntax.root_item(syntax.roots.items[ordinal as usize])
                else {
                    unreachable!("only type aliases enter the source index");
                };
                (alias.name.as_str(syntax) == name.as_str(syntax)).then_some(
                    if alias.expansion.is_valid() {
                        alias.expansion
                    } else {
                        alias.authored_expansion
                    },
                )
            })
    }

    pub(super) fn roots_for_symbol<'a>(
        &'a self,
        syntax: &'a SyntaxTrees,
        symbol: u32,
    ) -> impl Iterator<Item = ItemHandle> + 'a {
        self.installed
            .iter()
            .map(|index| index.as_ref())
            .chain(std::iter::once(self))
            .flat_map(move |index| {
                let start = index
                    .roots_by_symbol
                    .partition_point(|&(key, _)| key < symbol);
                index.roots_by_symbol[start..]
                    .iter()
                    .take_while(move |&&(key, _)| key == symbol)
            })
            .map(|&(_, ordinal)| syntax.roots.items[ordinal as usize])
    }

    pub(super) fn requirement_binding(
        &self,
        syntax: &SyntaxTrees,
        symbol: SymbolId,
    ) -> Option<ExpressionHandle> {
        self.roots_for_symbol(syntax, symbol.raw())
            .find_map(|handle| {
                let Item::Const(constant) = syntax.items.item(handle) else {
                    return None;
                };
                let value = constant.value();
                (value.is_valid()
                    && matches!(
                        syntax.expressions.expression(value),
                        ExpressionNode::RequirementBinding(_)
                    ))
                .then_some(value)
            })
    }

    #[inline]
    pub(super) fn trait_by_symbol(&self, symbol_id: u32) -> Option<ItemHandle> {
        let position = self
            .catalog()
            .trait_items
            .binary_search_by_key(&symbol_id, |&(id, _)| id)
            .ok()?;
        Some(self.catalog().trait_items[position].1)
    }

    #[inline]
    pub(super) fn data_items_for_symbol(&self, symbol_id: u32) -> &[(u32, ItemHandle)] {
        let start = self
            .catalog()
            .data_items
            .partition_point(|&(id, _)| id < symbol_id);
        let end = self
            .catalog()
            .data_items
            .partition_point(|&(id, _)| id <= symbol_id);
        &self.catalog().data_items[start..end]
    }

    #[inline]
    pub(super) fn is_atomic_type_symbol(&self, symbol_id: u32) -> bool {
        symbol_id != NONE_SENTINEL
            && (self.atomic_type_symbols.binary_search(&symbol_id).is_ok()
                || self.installed.as_ref().is_some_and(|index| {
                    index.atomic_type_symbols.binary_search(&symbol_id).is_ok()
                }))
    }

    #[inline]
    pub(super) fn const_by_symbol(&self, symbol_id: u32) -> Option<ConstDeclRecord> {
        // Body-local symbols follow the declarations, so most names can
        // bypass a binary search without indexing the whole symbol space.
        if symbol_id > self.catalog().consts.last()?.symbol_id {
            return None;
        }
        let position = self
            .catalog()
            .consts
            .binary_search_by_key(&symbol_id, |record| record.symbol_id)
            .ok()?;
        Some(self.catalog().consts[position])
    }

    fn rebuild_machine_index(&mut self) {
        self.first_contiguous_symbol =
            self.machines
                .first()
                .map(|record| record.symbol_id)
                .filter(|&first| {
                    self.machines.iter().enumerate().all(|(position, record)| {
                        record
                            .symbol_id
                            .checked_sub(first)
                            .map(|offset| offset as usize)
                            == Some(position)
                    })
                });
        if self.first_contiguous_symbol.is_some() || self.machines.is_empty() {
            self.machine_index.clear();
            return;
        }
        let capacity = self
            .machines
            .len()
            .saturating_mul(2)
            .next_power_of_two()
            .max(16);
        self.machine_index.clear();
        self.machine_index.resize(capacity, 0);
        let mask = capacity - 1;
        for (slot, record) in self.machines.iter().enumerate() {
            let mut bucket = hash_symbol_key(record.symbol_id) & mask;
            loop {
                let existing = self.machine_index[bucket];
                if existing == 0 {
                    self.machine_index[bucket] = (slot as u32) + 1;
                    break;
                }
                if self.machines[(existing - 1) as usize].symbol_id == record.symbol_id {
                    break;
                }
                bucket = (bucket + 1) & mask;
            }
        }
    }

    #[inline]
    fn lookup_local_machine(&self, symbol_id: u32) -> Option<MachineTemplateRecord> {
        if let Some(first) = self.first_contiguous_symbol {
            return self
                .machines
                .get(symbol_id.checked_sub(first)? as usize)
                .copied()
                .filter(|record| record.symbol_id == symbol_id);
        }
        let mask = self.machine_index.len().checked_sub(1)?;
        let mut bucket = hash_symbol_key(symbol_id) & mask;
        loop {
            let slot = self.machine_index[bucket];
            if slot == 0 {
                return None;
            }
            let record = self.machines[(slot - 1) as usize];
            if record.symbol_id == symbol_id {
                return Some(record);
            }
            bucket = (bucket + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn machine_by_symbol(&self, symbol_id: u32) -> Option<MachineTemplateRecord> {
        self.lookup_local_machine(symbol_id)
            .or_else(|| self.installed.as_deref()?.lookup_local_machine(symbol_id))
    }

    fn conformance_method_name<'a>(
        &self,
        syntax: &'a SyntaxTrees,
        record: &ConformanceMethodRecord,
    ) -> Option<&'a str> {
        if let Some(machine) =
            conformance_member_machine(syntax, record.conformance_item, record.member_index)
        {
            return Some(machine.name.as_str(syntax));
        }
        let template = self.machine_by_symbol(record.method_symbol_id)?;
        match template.body_source {
            MachineBodySource::TraitDefault { signature, .. } => {
                Some(syntax.items.state_signature(signature).name.as_str(syntax))
            }
            MachineBodySource::RootItem(_)
            | MachineBodySource::ConformanceMember { .. }
            | MachineBodySource::MathematicalEquation { .. } => None,
        }
    }

    pub(super) fn find_conformance_method(
        &self,
        syntax: &SyntaxTrees,
        receiver_type_id: u32,
        method_name: &str,
    ) -> Option<MachineTemplateRecord> {
        if receiver_type_id == NONE_SENTINEL || method_name.is_empty() {
            return None;
        }
        let start = self
            .catalog()
            .conformance_methods
            .partition_point(|record| record.receiver_type_id < receiver_type_id);
        let end = self
            .catalog()
            .conformance_methods
            .partition_point(|record| record.receiver_type_id <= receiver_type_id);
        for record in &self.catalog().conformance_methods[start..end] {
            if self.conformance_method_name(syntax, record) == Some(method_name) {
                return self.machine_by_symbol(record.method_symbol_id);
            }
        }
        None
    }

    pub(super) fn find_conformance_method_by_name(
        &self,
        syntax: &SyntaxTrees,
        conformance_name: &str,
        method_name: &str,
    ) -> Option<(MachineTemplateRecord, ItemHandle)> {
        if conformance_name.is_empty() || method_name.is_empty() {
            return None;
        }
        for record in &self.catalog().conformance_methods {
            let Item::Conformance(conformance) = syntax.items.item(record.conformance_item) else {
                continue;
            };
            let alias_matches = conformance
                .alias
                .as_ref()
                .is_some_and(|alias| alias.as_str(syntax) == conformance_name);
            if alias_matches
                && self.conformance_method_name(syntax, record) == Some(method_name)
                && let Some(template) = self.machine_by_symbol(record.method_symbol_id)
            {
                return Some((template, record.conformance_item));
            }
        }
        None
    }

    pub(super) fn find_conformance_method_by_symbol(
        &self,
        syntax: &SyntaxTrees,
        conformance_symbol_id: u32,
        method_name: &str,
    ) -> Option<(MachineTemplateRecord, ItemHandle)> {
        if conformance_symbol_id == NONE_SENTINEL || method_name.is_empty() {
            return None;
        }
        let mut members = self.catalog().conformance_methods.iter().filter(|record| {
            record.conformance_symbol_id == conformance_symbol_id
                && self.conformance_method_name(syntax, record) == Some(method_name)
        });
        let member = members.next()?;
        if members.next().is_some() {
            return None;
        }
        Some((
            self.machine_by_symbol(member.method_symbol_id)?,
            member.conformance_item,
        ))
    }

    pub(super) fn find_conformance_method_for_argument(
        &self,
        syntax: &SyntaxTrees,
        typed: &TypedSideTable,
        raw_tag: u32,
        method_name: &str,
    ) -> Option<(MachineTemplateRecord, ItemHandle)> {
        if let Some(descriptor) =
            TypeId::new(raw_tag).and_then(|argument| typed.type_pool.row(argument))
            && matches!(descriptor.kind, TypeKind::Data | TypeKind::GenericInstance)
        {
            let member = self.catalog().conformance_methods.iter().find(|record| {
                record.conformance_symbol_id == descriptor.data_first
                    && self.conformance_method_name(syntax, record) == Some(method_name)
            })?;
            return Some((
                self.machine_by_symbol(member.method_symbol_id)?,
                member.conformance_item,
            ));
        }
        let selected = prepared_source::side_table::decode_spec_symbol(raw_tag)?;
        self.find_conformance_method_by_symbol(syntax, selected, method_name)
    }

    pub(super) fn machine_syntax<'a>(
        &'a self,
        syntax: &'a SyntaxTrees,
        record: MachineTemplateRecord,
    ) -> Option<&'a Machine> {
        match record.body_source {
            MachineBodySource::TraitDefault { header, .. }
            | MachineBodySource::MathematicalEquation { header, .. } => {
                self.catalog().default_headers.get(header)
            }
            MachineBodySource::RootItem(item_handle) => {
                let Item::Machine(machine) = syntax.items.item(item_handle) else {
                    return None;
                };
                Some(machine)
            }
            MachineBodySource::ConformanceMember {
                conformance_item,
                member_index,
            } => conformance_member_machine(syntax, conformance_item, member_index),
        }
    }
}

#[inline]
const fn hash_symbol_key(symbol_id: u32) -> usize {
    let mut mixed = (symbol_id as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    mixed ^= mixed >> 30;
    mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    (mixed ^ (mixed >> 27)) as usize
}
