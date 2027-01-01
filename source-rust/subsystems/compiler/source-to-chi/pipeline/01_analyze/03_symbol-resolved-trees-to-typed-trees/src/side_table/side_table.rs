// Stage 03 additive zero-copy typing pass over frozen `SyntaxTrees`, `DenseSyntaxIndex`,
// and Stage 02's `ResolvedSideTable`.
//
// We never clone syntax nodes. `SideTableTyper` populates `TypedSideTable` in two sequential
// passes (`type_declarations`, then `type_bodies`) using dense `u32` slot arrays and flat
// open-addressed tables (`FlatFnvMap` / `FlatStrFnvMap`, zero `HashMap` / `BTreeMap`).
// `TypedSyntaxProgram` pairs the frozen frontend inputs with the resulting `TypedSideTable`
// and a parallel `refusal_messages` vector kept 1:1 with `typed.refusals()`.
//
// Two entry modes share the same typer:
// - `type_resolved_syntax_program`: full two-pass check over all
//   declarations and machine bodies.
// - `type_resolved_member_types`: declaration registration plus targeted `TypeReferenceHandle`
//   lowering for package member descriptions, skipping machine bodies and returning a sealed
//   `TypedMemberTypes` wrapper.

// Scope boundary: this module assigns canonical `TypeId`s, records sparse coercions, member
// fields, and call targets, and validates declaration/body type rules (including trait and
// conformance effect ceilings and callback lifetime positions). It does not monomorphize
// generics, fold dependent compile-time calls, or check ownership/proof obligations — those
// belong to Stage 04 (`typed-trees-to-prepared-typed-trees`) and Stage 06
// (`lowered-program-to-checked-program`). `TypedMemberTypes` is only for member descriptions;
// executable builds must run the full two-pass check.

// Provenance: mirrors the Omega-written Stage 03 passes in
// `source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/`
// (`type_declarations.omg` + `type_syntax.omg`) as the Rust differential oracle.
// Unit tests live in the sibling `tests` child module (`src/side_table/tests.rs`).

use arena::{FlatFnvMap, FlatStrFnvMap};
use generics::{
    ActiveGenericParam, GenericParamEntry, builtin_type_from_name, generic_bindings_for_owner,
    infer_generic_bindings, substitute_type, type_id_from_float_format,
    type_id_from_landed_integer,
};
use language_core::build_operations::BuildOperation;
use language_core::core_vocabulary::{
    CoreVocabulary, CoreVocabularyCatalog, ReflectionDeclaration,
};
use language_core::{OperationalModality, ReferenceAccess};
use source_text::{SourceId, SourceSpan};
use symbol_resolved_trees::side_table::{
    BuildCall, CallRouteKind, IntrinsicDeclaration, ResolvedSideTable, ResolvedSyntaxProgram,
    SymbolId,
};
use syntax_trees::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchFieldAction, MatchPattern,
    StaticMachineArgument, TableCallExpression, TableDestructurePattern, UnaryOperator,
};
use syntax_trees::item::{
    CapabilityContract, CapabilityContractKind, ConformanceItem, ConformanceMember,
    ConstDefinition, DataDefinition, DataMember, DomainDefinition, Item, ItemHandle, Machine,
    MeasureDefinition, ProofFact, State, StateSignature, TraitDefinition, TypeAliasDefinition,
    TypeParameterKind,
};
use syntax_trees::statement::{
    StatementHandle, StatementNode, TransitionGuardNode, TransitionTargetNode,
};
use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{
    ClassifiedModality, CoercionEntry, CoercionKind, FieldApplicationEntry, FixedArrayExtent,
    REFERENCE_ACCESS_MUTABLE, REFERENCE_ACCESS_SHARED, SECRECY_MODALITY_PARAM,
    SECRECY_MODALITY_SECRET, TypeId, TypeKind, TypeRefusal, TypeRefusalKind, TypedSideTable,
    TypedSideTableCounts,
};

/// Shared by direct initializer checks and queries reached during Psi execution.
pub const LATE_CODE_LAYOUT_REASON: &str = "late native code-layout metadata is unavailable to same-product semantic constant, type, layout, or optimization evaluation";

/// Scope key for unqualified global data names in `data_symbols_by_name`.
const GLOBAL_DATA_NAME_SCOPE: u32 = 0;

#[path = "declarations/aliases.rs"]
mod aliases;
#[path = "expressions/binding_domains.rs"]
mod binding_domains;
#[path = "expressions/bodies.rs"]
mod bodies;
#[path = "declarations/build_prelude.rs"]
mod build_prelude;
pub use build_prelude::BuildTypeDeclarations;
use build_prelude::{DeclarationNames, DeclarationSlice, DeclarationTable};
#[path = "expressions/calls/calls.rs"]
mod calls;
#[path = "declarations/conformance_checks.rs"]
mod conformance_checks;
#[path = "declarations/conformances.rs"]
mod conformances;
#[path = "declarations/const_arguments.rs"]
mod const_arguments;
#[path = "expressions/const_eval.rs"]
mod const_eval;
#[path = "declarations/contract_cycles.rs"]
mod contract_cycles;
#[path = "declarations/declarations.rs"]
mod declarations;
#[path = "expressions/destinations.rs"]
mod destinations;
#[path = "expressions/domain_accounting.rs"]
mod domain_accounting;
#[path = "expressions/domains_and_consts.rs"]
mod domains_and_consts;
#[path = "expressions/expressions.rs"]
mod expressions;
#[path = "declarations/generics.rs"]
mod generics;
#[path = "declarations/implementation_bounds.rs"]
mod implementation_bounds;
#[path = "declarations/items.rs"]
mod items;
#[path = "declarations/machines.rs"]
mod machines;
#[path = "queries/member_lookup.rs"]
mod member_lookup;
#[path = "expressions/openings_and_records.rs"]
mod openings_and_records;
mod parallel_bodies;
mod parallel_signatures;
mod secret;
mod type_pool_overlay;
use type_pool_overlay::{TypePoolOverlay, TyperTables};
#[path = "expressions/patterns.rs"]
mod patterns;
#[path = "expressions/reference_lifetimes.rs"]
mod reference_lifetimes;
#[path = "queries/refusals.rs"]
mod refusals;
#[path = "queries/retained_custody.rs"]
mod retained_custody;
#[path = "expressions/statements.rs"]
mod statements;
use refusals::Destination;
#[cfg(test)]
mod tests;
#[path = "declarations/type_references.rs"]
mod type_references;
#[path = "queries/visitors.rs"]
mod visitors;

/// Zero-copy typed syntax program pairing a frozen [`SyntaxTrees`], its [`DenseSyntaxIndex`],
/// Stage 02's [`ResolvedSideTable`], and Stage 03's additive [`TypedSideTable`].
#[derive(Debug, Clone)]
pub struct TypedSyntaxProgram {
    refusal_messages: Vec<std::sync::Arc<str>>, // 1:1 parallel with `typed.refusals()`; populated only via `record_diagnostic`.
    pub ast: SyntaxTrees,
    pub dense_index: DenseSyntaxIndex,
    pub resolved: ResolvedSideTable,
    pub typed: TypedSideTable,
}

impl TypedSyntaxProgram {
    /// Moves a [`ResolvedSyntaxProgram`] into Stage 03 without copying any syntax nodes,
    /// populating [`TypedSideTable`] in place over its frozen [`DenseSyntaxIndex`].
    pub fn from_resolved_program(program: ResolvedSyntaxProgram) -> Self {
        Self::type_program(program, |_| {})
    }

    fn type_program(
        program: ResolvedSyntaxProgram,
        observe: impl FnOnce(&SideTableTyper<'_>),
    ) -> Self {
        let mut typer = new_typer(&program.ast, &program.dense_index, &program.side_table);
        typer.type_declarations();
        observe(&typer);
        typer.type_bodies();
        typer.check_cyclic_contracts();
        let refusal_messages = typer.refusal_messages;
        let typed = typer.typed.finish();
        Self {
            refusal_messages,
            ast: program.ast,
            dense_index: program.dense_index,
            resolved: program.side_table,
            typed,
        }
    }

    /// Returns `true` when both Stage 02 resolution and Stage 03 typing recorded no refusals.
    #[inline]
    pub fn is_ok(&self) -> bool {
        self.resolved.is_ok() && self.typed.is_ok()
    }

    /// Looks up the canonical [`TypeId`] assigned to `expression`.
    #[inline]
    pub fn expression_type(&self, expression: ExpressionHandle) -> Option<TypeId> {
        let slot = self.dense_index.expression_slot(expression)?;
        self.typed.expression_type(slot)
    }

    /// Looks up the canonical [`TypeId`] lowered for `type_reference`.
    #[inline]
    pub fn type_reference_type(&self, type_reference: TypeReferenceHandle) -> Option<TypeId> {
        let slot = self.dense_index.type_reference_slot(type_reference)?;
        self.typed.type_reference_type(slot)
    }

    /// Looks up the canonical [`TypeId`] assigned to declaration `item`.
    #[inline]
    pub fn item_type(&self, item: ItemHandle) -> Option<TypeId> {
        let slot = self.dense_index.item_slot(item)?;
        self.typed.item_type(slot)
    }

    /// Looks up the canonical [`TypeId`] bound to local declaration `statement`.
    #[inline]
    pub fn local_type(&self, statement: StatementHandle) -> Option<TypeId> {
        let slot = self.dense_index.statement_slot(statement)?;
        self.typed.local_type(slot)
    }

    /// Looks up the sparse [`CoercionEntry`] recorded for `expression`, if any.
    #[inline]
    pub fn coercion_for_expression(&self, expression: ExpressionHandle) -> Option<CoercionEntry> {
        let slot = self.dense_index.expression_slot(expression)?;
        self.typed.coercion_for_expression(slot)
    }

    /// Looks up the resolved member field symbol/index recorded for `expression`, if any.
    #[inline]
    pub fn member_field_for_expression(&self, expression: ExpressionHandle) -> Option<u32> {
        let slot = self.dense_index.expression_slot(expression)?;
        self.typed.member_field_for_expression(slot)
    }

    /// Looks up the resolved call target symbol recorded for `expression`, if any.
    #[inline]
    pub fn call_target_for_expression(&self, expression: ExpressionHandle) -> Option<u32> {
        let slot = self.dense_index.expression_slot(expression)?;
        self.typed.call_target_for_expression(slot)
    }

    /// Returns all Stage 03 typing refusals in insertion order.
    #[inline]
    pub fn refusals(&self) -> &[TypeRefusal] {
        self.typed.refusals()
    }
}

fn is_target_namespace_entry_descriptor(first: Option<&str>, len: usize) -> bool {
    let Some(first) = first else {
        return false;
    };
    let namespace = match len {
        1 => match semantic_vocabulary::ProgramEntrySlotName::parse(first) {
            Some(slot) => slot.owner,
            None => return false,
        },
        2 => first,
        _ => return false,
    };
    matches!(
        namespace,
        "linux_x86_64"
            | "linux_arm64"
            | "linux_riscv64"
            | "macos_arm64"
            | "macos_x86_64"
            | "ios_arm64"
            | "ios_arm64_simulator"
            | "windows_x86_64"
            | "windows_arm64"
            | "wasm32_wasi"
            | "wasm32_wasi_p2"
            | "wasm32_freestanding"
            | "wasm64_wasi"
            | "wasm64_freestanding"
            | "uefi_x86_64"
    )
}

/// Runs Stage 03 additive typing over a frozen [`SyntaxTrees`], [`DenseSyntaxIndex`], and
/// Stage 02 [`ResolvedSideTable`], returning the populated [`TypedSideTable`].
#[cfg(test)]
fn type_resolved_syntax(
    ast: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
) -> TypedSideTable {
    let mut typer = new_typer(ast, dense_index, resolved);
    typer.type_declarations();
    typer.type_bodies();
    typer.typed.finish()
}

/// Only a member description may consume this judgment. Executable builds
/// require a fresh check of all declarations and bodies.
pub struct TypedMemberTypes(TypedSyntaxProgram);

impl TypedMemberTypes {
    pub fn declarations(&self) -> &TypedSyntaxProgram {
        &self.0
    }

    pub fn into_declarations(self) -> TypedSyntaxProgram {
        self.0
    }
}

pub fn type_resolved_member_types(
    member: symbol_resolved_trees::side_table::ResolvedMemberTypes,
    references: &[(TypeReferenceHandle, SourceSpan)],
) -> TypedMemberTypes {
    let ResolvedSyntaxProgram {
        ast,
        dense_index,
        side_table: resolved,
    } = member.program;
    let mut typer = new_typer(&ast, &dense_index, &resolved);
    typer.register_declaration_types(Some(&member.declarations));
    let domains = member
        .declarations
        .iter()
        .filter_map(|&handle| match ast.items.item(handle) {
            Item::Domain(domain) => Some((domain.target_type, domain.name.source_span())),
            Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => None,
        });
    for (reference, span) in domains.chain(references.iter().copied()) {
        let saved_lifetimes = typer.active_lifetimes.len();
        for &item_handle in &ast.roots.items {
            match ast.items.item(item_handle) {
                Item::Data(data) if data.name.source_span().source_id == span.source_id => {
                    typer.push_lifetimes(&data.lifetime_parameters);
                }
                Item::Trait(trait_def)
                    if trait_def.name.source_span().source_id == span.source_id =>
                {
                    typer.push_lifetimes(&trait_def.lifetime_parameters);
                    for &sig_handle in ast.items.state_signatures(trait_def.machines) {
                        let signature = ast.items.state_signature(sig_handle);
                        let matches_signature = signature.name.source_span() == span
                            || ast.items.state_parameters(signature.parameters).iter().any(
                                |&param_handle| {
                                    ast.items.state_parameter(param_handle).name.source_span()
                                        == span
                                },
                            );
                        if matches_signature {
                            typer.push_lifetimes(&signature.lifetime_parameters);
                        }
                    }
                }
                Item::Conformance(_)
                | Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Machine(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Trait(_)
                | Item::TypeAlias(_)
                | Item::Use(_) => {}
            }
        }
        if typer.lower_type_reference(reference, span).is_none() {
            typer.record_refusal(TypeRefusalKind::UndeclaredType, span, None, None);
        }
        typer.active_lifetimes.truncate(saved_lifetimes);
    }
    let typed = typer.typed.finish();
    TypedMemberTypes(TypedSyntaxProgram {
        refusal_messages: typer.refusal_messages,
        ast,
        dense_index,
        resolved,
        typed,
    })
}

/// Append-only rows grouped in registration order. A nested declaration
/// can interleave owners. One link per row avoids allocating a list for
/// each owner, and the indices stay valid across backfills.
#[derive(Clone, Copy, Debug)]
struct RowChain {
    first: u32,
    last: u32,
    count: u32,
}

#[derive(Clone, Debug, Default)]
struct RowGroups<Key: arena::FnvKey> {
    groups: FlatFnvMap<Key, RowChain>,
    next: Vec<u32>,
}

impl<Key: arena::FnvKey> RowGroups<Key> {
    fn append(&mut self, key: Key) {
        let row = u32::try_from(self.next.len()).expect("declaration index fits u32");
        assert_ne!(row, u32::MAX, "declaration index exhausted");
        self.next.push(u32::MAX);
        if let Some(chain) = self.groups.get_mut(key) {
            self.next[chain.last as usize] = row;
            chain.last = row;
            chain.count += 1;
        } else {
            self.groups.insert(
                key,
                RowChain {
                    first: row,
                    last: row,
                    count: 1,
                },
            );
        }
    }

    fn indices(&self, key: Key) -> impl Iterator<Item = usize> + Clone + '_ {
        let mut row = self.groups.get(key).map_or(u32::MAX, |chain| chain.first);
        std::iter::from_fn(move || {
            let index = row as usize;
            row = *self.next.get(index)?;
            Some(index)
        })
    }
}

#[derive(Clone, Default)]
struct PublicDomains {
    sources: RowGroups<usize>,
    symbols: Vec<SymbolId>,
}

impl PublicDomains {
    fn symbols_in(&self, source: usize) -> impl Iterator<Item = SymbolId> + '_ {
        self.sources
            .indices(source)
            .map(|index| self.symbols[index])
    }
}

fn new_typer<'input>(
    ast: &'input SyntaxTrees,
    dense_index: &'input DenseSyntaxIndex,
    resolved: &'input ResolvedSideTable,
) -> SideTableTyper<'input> {
    let counts = compute_side_table_counts(dense_index, resolved);
    // Index the frozen roots before registration. Forward references can be
    // queried while lowering declarations, including in member-only queries.
    // Keep the first root for shared scope symbols, just like a source-order scan.
    let mut domains_by_source = PublicDomains::default();
    let mut constant_slots = 0;
    let mut all_domain_items = Vec::new();
    let mut type_alias_items = Vec::new();
    let mut root_by_symbol = Vec::with_capacity(ast.roots.items.len());
    for &handle in &ast.roots.items {
        match ast.items.item(handle) {
            Item::Domain(_) => all_domain_items.push(handle),
            Item::TypeAlias(_) => type_alias_items.push(handle),
            Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Machine(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Trait(_)
            | Item::Use(_) => {}
        }
        if let Some(symbol) = resolved.item_symbol(dense_index, handle) {
            if let Item::Domain(domain) = ast.items.item(handle)
                && domain.is_public
            {
                let source = domain.name.source_span().source_id.0;
                domains_by_source.sources.append(source);
                domains_by_source.symbols.push(symbol);
            }
            let index = symbol.zero_based_index();
            if matches!(ast.items.item(handle), Item::Const(_)) {
                constant_slots = constant_slots.max(index + 1);
            }
            if index >= root_by_symbol.len() {
                root_by_symbol.resize(index + 1, ItemHandle::invalid());
            }
            if !root_by_symbol[index].is_valid() {
                root_by_symbol[index] = handle;
            }
        }
    }
    let mut typer = empty_typer(
        ast,
        dense_index,
        resolved,
        TypedSideTable::from_counts(counts),
    );
    let mut deferred_body_symbol_set: FlatFnvMap<u32, ()> = FlatFnvMap::new();
    if !resolved.deferred_body_symbols.is_empty() {
        deferred_body_symbol_set = FlatFnvMap::with_capacity(resolved.deferred_body_symbols.len());
        for &sym in &resolved.deferred_body_symbols {
            deferred_body_symbol_set.insert(sym.raw(), ());
        }
    }
    typer.deferred_body_symbol_set =
        DeclarationTable(std::borrow::Cow::Owned(deferred_body_symbol_set));
    typer.root_by_symbol = DeclarationTable(std::borrow::Cow::Owned(root_by_symbol));
    // Only a fresh declaration pass needs to defer implementation and generic storage checks.
    // Appended Build bodies already have the installed conformances and data field tables.
    typer.pending_data_implementations = Some(Vec::new());
    typer.pending_generic_storage_checks = Some(Vec::new());
    typer.domains_by_source = DeclarationTable(std::borrow::Cow::Owned(domains_by_source));
    typer.all_domain_items = DeclarationSlice::from_owned(all_domain_items);
    typer.type_alias_items = DeclarationSlice::from_owned(type_alias_items);
    typer.const_values_by_symbol.resize(constant_slots, None);
    typer.const_symbols.resize(counts.symbol_count, false);
    typer
}

fn empty_typer<'input>(
    ast: &'input SyntaxTrees,
    dense_index: &'input DenseSyntaxIndex,
    resolved: &'input ResolvedSideTable,
    typed: TypedSideTable,
) -> SideTableTyper<'input> {
    let mut typed_tables = TyperTables::new(typed);
    typed_tables.type_pool.secrecy_variants = secret::secrecy_variant_symbols(resolved);
    SideTableTyper {
        parallel_overlay: None,
        in_transition: false,
        refusal_messages: Vec::new(),
        unrestricted_boundary_parameters: Vec::new(),
        receiving: refusals::ReceivingContext::default(),
        last_builtin_truth_comparison: None,
        ast,
        dense_index,
        resolved,
        typed: typed_tables,
        root_by_symbol: DeclarationTable::default(),
        deferred_body_symbol_set: DeclarationTable::default(),
        domains_by_source: DeclarationTable::default(),
        all_domain_items: DeclarationSlice::default(),
        type_alias_items: DeclarationSlice::default(),
        data_names: DeclarationTable::default(),
        data_symbols_by_name: DeclarationNames::new(),
        data_symbols_by_source_name: DeclarationNames::new(),
        empty_data: DeclarationSlice::default(),
        data_sources: DeclarationTable::default(),
        machine_satisfies: DeclarationSlice::default(),
        callback_applications: DeclarationSlice::default(),
        const_param_callable_requirements: DeclarationSlice::default(),
        data_fields: DeclarationTable::default(),
        data_field_by_name: DeclarationNames::new(),
        data_field_by_position: DeclarationTable::default(),
        data_variants: DeclarationTable::default(),
        data_variant_by_name: DeclarationNames::new(),
        data_variant_by_ordinal: DeclarationTable::default(),
        data_variant_counts: DeclarationTable::default(),
        generic_params: DeclarationTable::default(),
        active_generic_params: Vec::new(),
        type_aliases: DeclarationTable::default(),
        active_alias_stack: Vec::new(),
        active_const_param_values: Vec::new(),
        boolean_family: None,
        positive_widths: DeclarationTable::default(),
        type_argument_depth: 0,
        type_lowering_depth: 0,
        type_argument_owner: None,
        conformance_owners: DeclarationSlice::default(),
        attached_methods: DeclarationTable::default(),
        active_machine_states: Vec::new(),
        signature_parameters: Vec::new(),
        local_bindings: Vec::new(),
        domain_visits: std::cell::RefCell::new(arena::EpochMarks::new(0)),
        custody_work: Default::default(),
        local_borrow_bindings: Vec::new(),
        local_carried_lifetimes: Vec::new(),
        trait_schemas: DeclarationSlice::default(),
        trait_schema_by_symbol: DeclarationTable::default(),
        conformance_keys: DeclarationSlice::default(),
        conformance_member_types: DeclarationSlice::default(),
        conformance_identities: DeclarationTable::default(),
        pending_operational_refinement_checks: Vec::new(),
        pending_selection_checks: Vec::new(),
        pending_data_implementations: None,
        pending_generic_storage_checks: None,
        domain_carrier_types: DeclarationTable::default(),
        domain_index_param_symbols: DeclarationTable::default(),
        owner_lifetime_counts: DeclarationTable::default(),
        active_lifetimes: Vec::new(),
        state_parameter_lifetimes: Vec::new(),
        state_binding_type_refs: Vec::new(),
        state_opened_packages: Vec::new(),
        state_return_lifetime: None,
        state_return_type_ref: TypeReferenceHandle::invalid(),
        state_return_has_declared_lifetime: false,
        const_values_by_symbol: DeclarationSlice::default(),
        const_symbols: DeclarationTable::default(),
        inferred_constants: DeclarationTable::default(),
        constant_depth: 0,
        case_type_equations: Vec::new(),
        active_type_equations: Vec::new(),
        active_secrecy_refinements: Vec::new(),
        active_const_equations: Vec::new(),
        active_carrier_families: Vec::new(),
        active_match_variants: Vec::new(),
        state_domain_constraints: Vec::new(),
        top_level_machines: DeclarationTable::default(),
        top_level_machine_by_symbol: DeclarationTable::default(),
        operator_machines: DeclarationTable::default(),
        callback_generic_owners: DeclarationTable::default(),
        in_contract: false,
        in_mathematical_definition: false,
        in_cast_run: false,
    }
}

/// Zero-copy Stage 03 entry point moving a [`ResolvedSyntaxProgram`] into a [`TypedSyntaxProgram`].
pub fn type_resolved_syntax_program(program: ResolvedSyntaxProgram) -> TypedSyntaxProgram {
    TypedSyntaxProgram::from_resolved_program(program)
}

// Pre-size dense symbol-indexed tables in one pass by scanning the highest raw
// SymbolId across all four Stage 02 resolution columns.
fn compute_side_table_counts(
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
) -> TypedSideTableCounts {
    let syntax_counts = dense_index.table_counts();
    let max_symbol_raw = resolved
        .expr_syms
        .as_slice()
        .iter()
        .chain(resolved.type_syms.as_slice().iter())
        .chain(resolved.item_syms.as_slice().iter())
        .chain(resolved.local_syms.as_slice().iter())
        .copied()
        .max()
        .unwrap_or(0);
    TypedSideTableCounts {
        expression_count: syntax_counts.expression_count,
        type_reference_count: syntax_counts.type_reference_count,
        item_count: syntax_counts.item_count,
        statement_count: syntax_counts.statement_count,
        symbol_count: max_symbol_raw as usize,
    }
}

// Duplicate declarations still reach typing during error recovery. Name lookup
// uses the last declaration, domain checking the first reference, and evidence
// must be checked if any declaration requires it.
#[derive(Clone, Copy)]
struct NamedField {
    index: usize,
    first_reference: TypeReferenceHandle,
    requires_evidence: bool,
}

type DataFieldEntry<'input> = FieldDeclaration<&'input str>;

#[derive(Debug, Clone)]
struct FieldDeclaration<Name> {
    owner_symbol: u32,
    field_index: u32,
    field_name: Name,
    field_type: TypeId,
    field_type_ref: TypeReferenceHandle,
    is_mathematical_evidence: bool,
}

/// Canonical affine linear form `constant + sum(coeff * var)` over active `const` generic parameters
/// (each keyed as `((owner_symbol as u64) << 32) | (param_index as u64)`).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct AffineLinearExpr {
    pub(super) constant: i128,
    pub(super) terms: Vec<(u64, i128)>,
}

impl AffineLinearExpr {
    pub(super) fn from_const(value: i128) -> Self {
        Self {
            constant: value,
            terms: Vec::new(),
        }
    }

    pub(super) fn from_var(owner_symbol: u32, parameter_index: u32) -> Self {
        let key = ((owner_symbol as u64) << 32) | (parameter_index as u64);
        Self {
            constant: 0,
            terms: vec![(key, 1)],
        }
    }

    pub(super) fn is_zero(&self) -> bool {
        self.constant == 0 && self.terms.is_empty()
    }

    pub(super) fn normalize(&mut self) {
        self.terms.sort_unstable_by_key(|&(var, _)| var);
        self.terms.dedup_by(|later, earlier| {
            if later.0 != earlier.0 {
                return false;
            }
            earlier.1 = earlier.1.saturating_add(later.1);
            true
        });
        self.terms.retain(|&(_, coefficient)| coefficient != 0);
        // Reduce by GCD to keep coefficients small under repeated elimination.
        let mut divisor = self.constant.unsigned_abs();
        for &(_, coeff) in &self.terms {
            divisor = gcd_u128(divisor, coeff.unsigned_abs());
        }
        if divisor > 1 {
            let signed_div = divisor as i128;
            self.constant /= signed_div;
            for (_, coeff) in &mut self.terms {
                *coeff /= signed_div;
            }
        }
    }

    pub(super) fn add(&self, other: &Self) -> Option<Self> {
        let mut result = Self {
            constant: self.constant.checked_add(other.constant)?,
            terms: Vec::with_capacity(self.terms.len() + other.terms.len()),
        };
        result.terms.extend_from_slice(&self.terms);
        result.terms.extend_from_slice(&other.terms);
        result.normalize();
        Some(result)
    }

    pub(super) fn sub(&self, other: &Self) -> Option<Self> {
        let mut result = Self {
            constant: self.constant.checked_sub(other.constant)?,
            terms: Vec::with_capacity(self.terms.len() + other.terms.len()),
        };
        result.terms.extend_from_slice(&self.terms);
        for &(var, coeff) in &other.terms {
            result.terms.push((var, coeff.checked_neg()?));
        }
        result.normalize();
        Some(result)
    }

    pub(super) fn scale(&self, factor: i128) -> Option<Self> {
        if factor == 0 {
            return Some(Self::default());
        }
        let mut terms = Vec::with_capacity(self.terms.len());
        for &(var, coeff) in &self.terms {
            terms.push((var, coeff.checked_mul(factor)?));
        }
        let mut result = Self {
            constant: self.constant.checked_mul(factor)?,
            terms,
        };
        result.normalize();
        Some(result)
    }

    fn eliminate_with(&mut self, pivot: &Self) {
        let Some(&(pivot_var, pivot_coeff)) = pivot.terms.first() else {
            return;
        };
        let Some(&(_, self_coeff)) = self.terms.iter().find(|&&(var, _)| var == pivot_var) else {
            return;
        };
        let Some(scaled_self) = self.scale(pivot_coeff) else {
            return;
        };
        let Some(scaled_pivot) = pivot.scale(self_coeff) else {
            return;
        };
        if let Some(reduced) = scaled_self.sub(&scaled_pivot) {
            *self = reduced;
        }
    }

    pub(super) fn is_zero_modulo(&self, equations: &[Self]) -> bool {
        let mut current = self.clone();
        current.normalize();
        if current.is_zero() {
            return true;
        }
        if equations.is_empty() {
            return false;
        }
        let mut basis: Vec<Self> = Vec::with_capacity(equations.len());
        for eq in equations {
            let mut row = eq.clone();
            row.normalize();
            for pivot in &basis {
                row.eliminate_with(pivot);
            }
            if !row.is_zero() && !row.terms.is_empty() {
                basis.push(row);
            }
        }
        for pivot in &basis {
            current.eliminate_with(pivot);
        }
        current.is_zero()
    }
}

fn gcd_u128(mut first: u128, mut second: u128) -> u128 {
    while second != 0 {
        let remainder = first % second;
        first = second;
        second = remainder;
    }
    first
}

type VariantPayloadField<'input> = PayloadDeclaration<&'input str>;

#[derive(Debug, Clone)]
struct PayloadDeclaration<Name> {
    field_type_ref: TypeReferenceHandle,
    field_index: u32,
    field_name: Name,
    field_type: TypeId,
    is_mathematical_evidence: bool,
}

type DataVariantEntry<'input> = VariantDeclaration<&'input str>;

#[derive(Debug, Clone)]
struct VariantDeclaration<Name> {
    owner_symbol: u32,
    variant_name: Name,
    fields: std::sync::Arc<[PayloadDeclaration<Name>]>,
}

#[derive(Clone, Copy)]
struct RegisteredMachine<'input> {
    item_slot: Option<u32>,
    declaration: &'input Machine,
    symbol: Option<SymbolId>,
    signature: TypeId,
}

#[derive(Clone)]
struct OperatorMachine {
    spelling: language_core::OperatorSpelling,
    symbol: Option<SymbolId>,
    machine_type: TypeId,
    private_declaration: Option<SourceSpan>,
    domains: [std::sync::Arc<[SymbolId]>; 2],
}

#[derive(Debug, Clone)]
struct AttachedMethodEntry {
    owner_symbol: u32,
    method_name: std::sync::Arc<str>,
    method_symbol: Option<SymbolId>,
    signature_type: TypeId,
    generic_owner_symbol: Option<u32>,
}

#[derive(Debug, Default, Clone)]
struct AttachedMethods {
    entries: Vec<AttachedMethodEntry>,
    by_owner: RowGroups<u32>,
}

impl AttachedMethods {
    fn push(&mut self, entry: AttachedMethodEntry) {
        self.by_owner.append(entry.owner_symbol);
        self.entries.push(entry);
    }

    #[inline]
    fn find_by_owner_and_name(
        &self,
        owner_symbol: u32,
        method_name: &str,
    ) -> Option<&AttachedMethodEntry> {
        self.by_owner
            .indices(owner_symbol)
            .map(|index| &self.entries[index])
            .find(|entry| entry.method_name.as_ref() == method_name)
    }
}

impl std::ops::Deref for AttachedMethods {
    type Target = [AttachedMethodEntry];
    fn deref(&self) -> &Self::Target {
        &self.entries
    }
}

#[derive(Debug, Clone, Copy)]
struct TypeAliasEntry {
    symbol_id: u32,
    expansion_reference: TypeReferenceHandle,
}

#[derive(Debug, Clone)]
struct LocalBindingEntry<'input> {
    type_reference: TypeReferenceHandle,
    symbol_id: Option<SymbolId>,
    name_text: &'input str,
    type_id: TypeId,
    domain: Option<SymbolId>,
    domain_unknown: bool,
    is_parameter: bool,
}

#[derive(Debug, Clone)]
struct TraitMethodEntry {
    id: typed_trees::side_table::TraitMethodId,
    name: std::sync::Arc<str>,
    signature_handle: syntax_trees::item::StateSignatureHandle,
    signature_type: TypeId,
    method_generic_owner: u32,
    parameter_domains: std::sync::Arc<[Option<SymbolId>]>,
    has_default: bool,
    effects: MethodEffects,
}

#[derive(Debug, Clone, Copy)]
struct MethodEffects {
    blocks: OperationalModality,
    suspends: OperationalModality,
}

#[derive(Debug, Clone, Copy)]
enum RefinedAxis {
    Blocking,
    Suspension,
}

impl MethodEffects {
    // A missing axis imposes no ceiling. If both fail, diagnose the
    // first written keyword, as the hosted clause walk does.
    fn violation(self, limit: &StateSignature) -> Option<RefinedAxis> {
        [
            (
                limit.blocks_keyword_source_spans.first(),
                self.blocks,
                limit.block_modality,
                RefinedAxis::Blocking,
            ),
            (
                limit.suspends_keyword_source_spans.first(),
                self.suspends,
                limit.suspend_modality,
                RefinedAxis::Suspension,
            ),
        ]
        .into_iter()
        .filter_map(|(keyword, actual, ceiling, axis)| {
            let start = keyword?.span.start;
            (!actual.satisfies(ceiling)).then_some((start, axis))
        })
        .min_by_key(|&(start, _)| start)
        .map(|(_, axis)| axis)
    }
}

#[derive(Debug, Clone, Copy)]
struct InheritedMethod {
    application: TypeId,
    signature_index: u32,
    member_index: u32,
    method_owner: u32,
}

#[derive(Clone)]
struct ConformanceMethod {
    conformance_symbol: u32,
    inherited: Option<InheritedMethod>,
    name: std::sync::Arc<str>,
    signature: TypeId,
    effects: MethodEffects,
}

#[derive(Debug, Clone)]
struct TraitSchemaEntry {
    symbol_id: u32,
    name: std::sync::Arc<str>,
    type_param_count: u32,
    lifetime_param_count: u32,
    declaration: ItemHandle,
    parent_applications: std::sync::Arc<[TypeId]>,
    refined_application: Option<TypeId>,
    const_param_trait_requirements: std::sync::Arc<[(u32, SymbolId)]>,
    methods: std::sync::Arc<[TraitMethodEntry]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LifetimeBinding {
    Unresolved,
    Static,
    Parameter(usize),
    Inferred,
}

#[derive(Debug, Clone)]
struct CallbackLifetimes {
    parameter_count: usize,
    arguments: std::sync::Arc<[(usize, std::sync::Arc<[LifetimeBinding]>)]>,
}

#[derive(Debug, Clone)]
struct ConformanceKeyEntry {
    lifetimes: CallbackLifetimes,
    trait_symbol: u32,
    alias_symbol: Option<SymbolId>,
    argument_types: std::sync::Arc<[TypeId]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ConformanceMemberIdentity {
    Selected(SymbolId),
    TraitDefault {
        declaring_trait: std::sync::Arc<str>,
        requirement_ordinal: usize,
    },
    OwnMember(u32, usize),
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ConformanceValueIdentity {
    trait_symbol: u32,
    type_param_symbols: std::sync::Arc<[u32]>,
    argument_types: std::sync::Arc<[TypeId]>,
    members: std::sync::Arc<[(std::sync::Arc<str>, ConformanceMemberIdentity)]>,
}

#[derive(Debug, Clone)]
struct CaseTypeEquationEntry {
    owner_symbol: u32,
    variant_name: std::sync::Arc<str>,
    param_index: u32,
    concrete_type: TypeId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CanonicalLifetime {
    Outer(usize),
    Binder(usize),
    Named(std::sync::Arc<str>),
    Elided,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CanonicalBinderType {
    Unit,
    OuterTypeParam(usize),
    Lowered(TypeId),
    Named(std::sync::Arc<str>),
    Reference {
        access: ReferenceAccess,
        lifetime: CanonicalLifetime,
        referee: std::sync::Arc<CanonicalBinderType>,
    },
    Slice(std::sync::Arc<CanonicalBinderType>),
    FixedArray {
        element: std::sync::Arc<CanonicalBinderType>,
        length: Option<usize>,
    },
    Generic {
        base: std::sync::Arc<str>,
        lifetimes: std::sync::Arc<[CanonicalLifetime]>,
        arguments: std::sync::Arc<[CanonicalBinderType]>,
    },
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CanonicalCallableBinder {
    binder_lifetime_count: usize,
    parameters: std::sync::Arc<[CanonicalBinderType]>,
    return_type: CanonicalBinderType,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum CarrierIntegerFamily {
    Any,
    Signed,
    Unsigned,
    FixedWidth,
}

struct SideTableTyper<'input> {
    parallel_overlay: Option<parallel_bodies::BodyTyperScratch<'input>>,
    // Operator selection is the first point where an ordinary-looking value
    // operation can be known to call a user machine.
    in_transition: bool,
    // Diagnostic and boundary-parameter state.
    refusal_messages: Vec<std::sync::Arc<str>>, // 1:1 parallel with `typed.refusals()`; push only via `record_diagnostic`.
    unrestricted_boundary_parameters: Vec<SymbolId>,
    receiving: refusals::ReceivingContext<'input>,
    last_builtin_truth_comparison: Option<ExpressionHandle>,

    // Frozen frontend inputs and output side-table.
    root_by_symbol: DeclarationTable<'input, Vec<ItemHandle>>,
    deferred_body_symbol_set: DeclarationTable<'input, FlatFnvMap<u32, ()>>,
    domains_by_source: DeclarationTable<'input, PublicDomains>,
    all_domain_items: DeclarationSlice<'input, ItemHandle>,
    type_alias_items: DeclarationSlice<'input, ItemHandle>,
    ast: &'input SyntaxTrees,
    dense_index: &'input DenseSyntaxIndex,
    resolved: &'input ResolvedSideTable,
    typed: TyperTables<'input>,

    // Nominal data, field, and variant indexes.
    data_names: DeclarationTable<'input, FlatFnvMap<u32, &'input str>>,
    data_symbols_by_name: DeclarationNames<'input, Option<u32>>, // `None` value is a collision sentinel meaning multiple data types share this name.
    data_symbols_by_source_name: DeclarationNames<'input, Option<u32>>, // Same collision-sentinel convention, scoped per `SourceId`.
    /// Nominal declarations whose default domain directly requires false.
    empty_data: DeclarationSlice<'input, TypeId>,
    data_sources: DeclarationTable<'input, FlatFnvMap<u32, SourceId>>,
    machine_satisfies: DeclarationSlice<
        'input,
        (
            SymbolId,
            SymbolId,
            std::sync::Arc<str>,
            std::sync::Arc<[TypeId]>,
            CallbackLifetimes,
        ),
    >,
    callback_applications:
        DeclarationSlice<'input, (TypeReferenceHandle, std::sync::Arc<[TypeId]>)>,
    const_param_callable_requirements: DeclarationSlice<
        'input,
        (
            u32,
            u32,
            typed_trees::side_table::TraitMethodId,
            std::sync::Arc<[TypeId]>,
        ),
    >,
    data_fields: DeclarationTable<'input, Vec<DataFieldEntry<'input>>>,
    data_field_by_name: DeclarationNames<'input, NamedField>,
    data_field_by_position: DeclarationTable<'input, FlatFnvMap<(u32, u32), usize>>,
    data_variants: DeclarationTable<'input, Vec<DataVariantEntry<'input>>>,
    data_variant_by_name: DeclarationNames<'input, usize>,
    data_variant_by_ordinal: DeclarationTable<'input, FlatFnvMap<(u32, u32), usize>>,
    data_variant_counts: DeclarationTable<'input, FlatFnvMap<u32, u32>>,

    // Generic, alias, and const-parameter scopes.
    generic_params: DeclarationTable<'input, generics::GenericParameters>,
    active_generic_params: Vec<ActiveGenericParam>,
    type_aliases: DeclarationTable<'input, FlatFnvMap<u32, TypeReferenceHandle>>,
    active_alias_stack: Vec<u32>, // Cycle-detection stack for recursive type-alias expansion.
    active_const_param_values: Vec<(SymbolId, u64)>,
    boolean_family: Option<SymbolId>,
    // Resolved const parameter -> its declaring machine, only for proven widths.
    positive_widths: DeclarationTable<'input, FlatFnvMap<u32, u32>>,
    type_argument_depth: usize,
    type_lowering_depth: u16,
    type_argument_owner: Option<u32>,

    // Traits, conformances, domains, and methods.
    conformance_owners: DeclarationSlice<'input, u32>,
    attached_methods: DeclarationTable<'input, AttachedMethods>,
    active_machine_states: Vec<(&'input str, TypeId)>,
    signature_parameters: Vec<TypeId>,
    local_bindings: Vec<LocalBindingEntry<'input>>,
    domain_visits: std::cell::RefCell<arena::EpochMarks>,
    custody_work: std::cell::RefCell<arena::Arena<(ExpressionHandle, bool)>>,
    local_borrow_bindings: Vec<(usize, &'input str)>,
    local_carried_lifetimes: Vec<(usize, Vec<LifetimeBinding>)>,
    trait_schemas: DeclarationSlice<'input, TraitSchemaEntry>,
    trait_schema_by_symbol: DeclarationTable<'input, FlatFnvMap<u32, usize>>,
    conformance_keys: DeclarationSlice<'input, ConformanceKeyEntry>,
    conformance_member_types: DeclarationSlice<'input, ConformanceMethod>,
    conformance_identities: DeclarationTable<'input, FlatFnvMap<u32, ConformanceValueIdentity>>,
    pending_operational_refinement_checks: Vec<(SymbolId, SymbolId, SourceSpan)>,
    pending_selection_checks: Vec<(SymbolId, SymbolId, std::sync::Arc<[TypeId]>, SourceSpan)>,
    // Drain after registering all conformances, then check body references immediately.
    pending_data_implementations: Option<Vec<(TypeId, TypeId, SourceSpan)>>,
    pending_generic_storage_checks: Option<Vec<(TypeId, SourceSpan)>>,
    domain_carrier_types: DeclarationTable<'input, FlatFnvMap<u32, TypeId>>,
    domain_index_param_symbols:
        DeclarationTable<'input, FlatFnvMap<u32, std::sync::Arc<[Option<u32>]>>>,

    // Active state lifetime and return-type tracking.
    owner_lifetime_counts: DeclarationTable<'input, FlatFnvMap<u32, u32>>,
    active_lifetimes: Vec<&'input str>, // Lexical stack saved and truncated by `push_lifetimes`.
    state_parameter_lifetimes: Vec<(&'input str, Option<LifetimeBinding>)>,
    state_binding_type_refs: Vec<(&'input str, TypeReferenceHandle)>,
    state_opened_packages: Vec<OpenedPackageState<'input>>,
    state_return_lifetime: Option<LifetimeBinding>,
    state_return_type_ref: TypeReferenceHandle,
    state_return_has_declared_lifetime: bool,

    // Constant evaluation and type-equation narrowing state.
    const_values_by_symbol: DeclarationSlice<'input, Option<u64>>, // Through the highest declared constant, excluding trailing local symbols.
    const_symbols: DeclarationTable<'input, Vec<bool>>, // Dense Vec sized to `counts.symbol_count`, indexed by zero-based `SymbolId`.
    inferred_constants: DeclarationTable<'input, Vec<(SymbolId, ItemHandle, bool)>>,
    constant_depth: usize,
    case_type_equations: Vec<CaseTypeEquationEntry>,
    active_type_equations: Vec<(TypeId, TypeId)>,
    active_secrecy_refinements: Vec<(u32, secret::SecrecyRefinement)>,
    active_const_equations: Vec<AffineLinearExpr>,
    active_carrier_families: Vec<(u32, CarrierIntegerFamily)>,
    active_match_variants: Vec<(u32, std::sync::Arc<str>)>,
    state_domain_constraints: Vec<(u32, u32, std::sync::Arc<[TypeId]>)>,

    // Top-level machine lookup tables and contract-mode flag.
    top_level_machines: DeclarationTable<'input, Vec<RegisteredMachine<'input>>>,
    top_level_machine_by_symbol: DeclarationTable<'input, FlatFnvMap<u32, usize>>,
    operator_machines: DeclarationTable<'input, Vec<OperatorMachine>>,
    // (declaring owner, parameter index) -> generic signature of the callback.
    callback_generic_owners: DeclarationTable<'input, FlatFnvMap<(u32, u32), u32>>,
    in_contract: bool, // True while typing requires/ensures/invariant clauses where contract-only forms are allowed.
    in_mathematical_definition: bool, // True while typing `let` mathematical definition bodies where curried arrow calls are direct.
    in_cast_run: bool, // True while typing inner entries of a simultaneous domain-cast run.
}

impl<'input> SideTableTyper<'input> {
    fn root_handle(&self, symbol: SymbolId) -> Option<ItemHandle> {
        self.root_by_symbol
            .get(symbol.zero_based_index())
            .copied()
            .filter(|handle| handle.is_valid())
    }

    fn root_declaration(&self, symbol: SymbolId) -> Option<&'input Item> {
        Some(self.ast.items.item(self.root_handle(symbol)?))
    }

    fn is_never_type(&self, type_id: TypeId) -> bool {
        type_id == TypeId::NEVER || self.empty_data.contains(&type_id)
    }

    fn unify_binary_types(&self, left: TypeId, right: TypeId) -> Option<TypeId> {
        if let Some(unified) = self.typed.type_pool.unify_types(left, right) {
            return Some(unified);
        }
        if self.is_generic_width_integer(left).is_some()
            && self.typed.type_pool.kind(right) == Some(TypeKind::UntypedInt)
        {
            return Some(left);
        }
        if self.typed.type_pool.kind(left) == Some(TypeKind::UntypedInt)
            && self.is_generic_width_integer(right).is_some()
        {
            return Some(right);
        }
        match (
            self.typed.type_pool.kind(left),
            self.typed.type_pool.kind(right),
        ) {
            (Some(TypeKind::Float | TypeKind::UntypedFloat), Some(TypeKind::UntypedInt)) => {
                Some(left)
            }
            (Some(TypeKind::UntypedInt), Some(TypeKind::Float | TypeKind::UntypedFloat)) => {
                Some(right)
            }
            _ => None,
        }
    }
    fn is_rigid_active_generic_parameter(&self, type_id: TypeId) -> bool {
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return false;
        };
        if row.kind != TypeKind::GenericParam {
            return false;
        }
        self.active_generic_params.iter().any(|active| {
            self.generic_params
                .for_owner(active.owner_symbol)
                .any(|entry| {
                    entry.param_index == active.param_index
                        && entry
                            .param_symbol
                            .is_some_and(|sym| sym.raw() == row.data_first)
                })
        })
    }

    fn is_generic_parameter_type(&self, type_id: TypeId) -> bool {
        self.typed
            .type_pool
            .row(type_id)
            .is_some_and(|row| row.kind == TypeKind::GenericParam)
    }

    fn is_discard_assignment_target(&self, target: ExpressionHandle) -> bool {
        if !target.is_valid() {
            return false;
        }
        let ExpressionNode::Name {
            members,
            application: None,
        } = self.ast.expressions.expression(target)
        else {
            return false;
        };
        let path_members = self.ast.expressions.identifier_path_members(*members);
        path_members.len() == 1 && path_members[0].as_str(self.ast) == "_"
    }

    fn record_refusal(
        &mut self,
        kind: TypeRefusalKind,
        span: SourceSpan,
        expected_type: Option<TypeId>,
        found_type: Option<TypeId>,
    ) {
        let message =
            self.refusal_message(kind, expected_type, found_type, Destination::Value, None);
        self.record_diagnostic(kind, span, expected_type, found_type, message);
    }

    fn record_diagnostic(
        &mut self,
        kind: TypeRefusalKind,
        span: SourceSpan,
        expected_type: Option<TypeId>,
        found_type: Option<TypeId>,
        message: String,
    ) {
        self.refusal_messages.push(std::sync::Arc::from(message));
        self.typed.record_refusal(TypeRefusal {
            kind,
            span,
            expected_type,
            found_type,
        });
    }

    #[inline]
    fn is_deferred_body_symbol(&self, symbol: SymbolId) -> bool {
        !self.deferred_body_symbol_set.is_empty()
            && self.deferred_body_symbol_set.contains_key(symbol.raw())
    }

    fn bind_symbol_type(&mut self, symbol: SymbolId, type_id: TypeId) {
        let slot = symbol.zero_based_index();
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay.symbols.append((slot as u32, type_id.raw()));
            overlay
                .writes
                .append(parallel_bodies::BodyWrite::SymbolType {
                    symbol_slot: slot as u32,
                    type_id,
                });
            return;
        }
        self.typed.symbol_types.ensure_slot_capacity(slot + 1);
        if self.typed.sym_storage_usage.len() <= slot {
            self.typed.sym_storage_usage.resize(slot + 1, 0);
        }
        let _ = self.typed.bind_symbol_type(slot as u32, type_id);
    }

    #[inline]
    fn bind_item_type_recorded(&mut self, slot: u32, type_id: TypeId) {
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay
                .writes
                .append(parallel_bodies::BodyWrite::ItemType { slot, type_id });
            overlay.items.append((slot, type_id.raw()));
            return;
        }
        let _ = self.typed.bind_item_type(slot, type_id);
    }

    #[inline]
    fn record_build_only_machine_recorded(&mut self, slot: u32) {
        self.typed.record_build_only_machine(slot);
        if let Some(overlay) = &mut self.parallel_overlay {
            overlay
                .writes
                .append(parallel_bodies::BodyWrite::BuildOnlyMachine { slot });
        }
    }

    fn unwrap_layout_storage_value_type(&self, type_id: TypeId) -> Option<TypeId> {
        let row = self.typed.type_pool.row(type_id)?;
        if row.kind != TypeKind::GenericInstance {
            return None;
        }
        if !self
            .resolved
            .layout_storage_symbols
            .iter()
            .any(|symbol| symbol.raw() == row.data_first)
        {
            return None;
        }
        let arguments = self
            .typed
            .type_pool
            .arguments_slice(row.data_second, row.data_third);
        TypeId::new(*arguments.first()?)
    }

    fn symbol_type(&self, symbol: SymbolId) -> Option<TypeId> {
        let slot = symbol.zero_based_index() as u32;
        if let Some(overlay) = &self.parallel_overlay {
            return overlay
                .symbols
                .storage_slice()
                .iter()
                .rev()
                .find(|entry| entry.0 == slot)
                .and_then(|entry| TypeId::new(entry.1))
                .or_else(|| overlay.base_typed.symbol_type(slot));
        }
        self.typed.symbol_type(slot)
    }

    fn read_item_type(&self, slot: u32) -> Option<TypeId> {
        if let Some(overlay) = &self.parallel_overlay {
            return overlay
                .items
                .storage_slice()
                .iter()
                .rev()
                .find(|entry| entry.0 == slot)
                .and_then(|entry| TypeId::new(entry.1))
                .or_else(|| overlay.base_typed.item_type(slot));
        }
        self.typed.item_type(slot)
    }

    // Only declaration passes publish trait relations. Domain writes
    // are recorded separately and never change the inheritance graph.
    fn declaration_tables(&self) -> &TypedSideTable {
        self.parallel_overlay
            .as_ref()
            .map_or(&self.typed, |overlay| overlay.base_typed)
    }

    // Record a nominal data name; if two distinct symbols share the same name (globally
    // or within a source file), overwrite the slot with `None` so unqualified lookup fails closed.
    fn record_data_name(&mut self, symbol_id: u32, name: &'input str, source: Option<SourceId>) {
        if self.data_names.insert(symbol_id, name).is_none() {
            match self
                .data_symbols_by_name
                .get_mut(GLOBAL_DATA_NAME_SCOPE, name)
            {
                None => {
                    self.data_symbols_by_name
                        .insert(GLOBAL_DATA_NAME_SCOPE, name, Some(symbol_id));
                }
                Some(slot) => {
                    if *slot != Some(symbol_id) {
                        *slot = None;
                    }
                }
            }
        }
        let resolved_source = source.or_else(|| self.data_sources.get(symbol_id).copied());
        if let Some(source_id) = source {
            self.data_sources.insert(symbol_id, source_id);
        }
        if let Some(source_id) = resolved_source {
            match self
                .data_symbols_by_source_name
                .get_mut(source_id.0 as u32, name)
            {
                None => {
                    self.data_symbols_by_source_name.insert(
                        source_id.0 as u32,
                        name,
                        Some(symbol_id),
                    );
                }
                Some(slot) => {
                    if *slot != Some(symbol_id) {
                        *slot = None;
                    }
                }
            }
        }
    }

    #[inline]
    fn find_trait_schema(&self, symbol_id: u32) -> Option<&TraitSchemaEntry> {
        let &index = self.trait_schema_by_symbol.get(symbol_id)?;
        self.trait_schemas.get(index)
    }

    fn record_alias(&mut self, entry: TypeAliasEntry) {
        self.type_aliases
            .insert(entry.symbol_id, entry.expansion_reference);
    }

    #[inline]
    fn find_alias(&self, symbol_id: u32) -> Option<TypeReferenceHandle> {
        self.type_aliases.get(symbol_id).copied()
    }

    fn record_data_field(&mut self, entry: DataFieldEntry<'input>) {
        let index = self.data_fields.len();
        if let Some(field) = self
            .data_field_by_name
            .get_mut(entry.owner_symbol, entry.field_name)
        {
            field.index = index;
            field.requires_evidence |= entry.is_mathematical_evidence;
        } else {
            self.data_field_by_name.insert(
                entry.owner_symbol,
                entry.field_name,
                NamedField {
                    index,
                    first_reference: entry.field_type_ref,
                    requires_evidence: entry.is_mathematical_evidence,
                },
            );
        }
        self.data_field_by_position.insert(
            (entry.owner_symbol, entry.field_index),
            self.data_fields.len(),
        );
        self.data_fields.push(entry);
    }

    #[inline]
    fn data_field(
        &self,
        owner_symbol: u32,
        field_name: &str,
        position: Option<u32>,
    ) -> Option<&DataFieldEntry<'input>> {
        let &index = match position {
            Some(position) => self.data_field_by_position.get((owner_symbol, position))?,
            None => &self.data_field_by_name.get(owner_symbol, field_name)?.index,
        };
        self.data_fields.get(index)
    }

    #[inline]
    fn lookup_data_field_by_name(
        &self,
        owner_symbol: u32,
        field_name: &str,
    ) -> Option<(u32, TypeId)> {
        let field = self.data_field(owner_symbol, field_name, None)?;
        Some((field.field_index, field.field_type))
    }

    fn push_lifetimes(
        &mut self,
        lifetimes: &'input [syntax_trees::identifier::Identifier],
    ) -> usize {
        let saved_depth = self.active_lifetimes.len();
        for lifetime in lifetimes {
            self.active_lifetimes.push(lifetime.as_str(self.ast));
        }
        saved_depth
    }

    fn lifetime_binding(&self, name: &str) -> Option<LifetimeBinding> {
        match name {
            "static" => Some(LifetimeBinding::Static),
            "_" | "" => Some(LifetimeBinding::Inferred),
            _ => self
                .active_lifetimes
                .iter()
                .rposition(|declared| *declared == name)
                .map(LifetimeBinding::Parameter),
        }
    }

    fn is_lifetime_in_scope(&self, name: &str) -> bool {
        self.lifetime_binding(name).is_some()
    }

    // Preserve lifetime positions before ordinary type interning erases them.
    fn callback_lifetimes(
        &self,
        parameter_count: usize,
        references: &[TypeReferenceHandle],
    ) -> CallbackLifetimes {
        let mut arguments = Vec::new();
        for (position, &reference) in references.iter().enumerate() {
            let TypeReferenceNode::Generic {
                lifetime_arguments, ..
            } = self.ast.type_references.type_reference(reference)
            else {
                continue;
            };
            if lifetime_arguments.is_empty() {
                continue;
            }
            let bindings = lifetime_arguments
                .iter()
                .map(|name| match self.lifetime_binding(name.as_str(self.ast)) {
                    Some(LifetimeBinding::Parameter(index)) => {
                        let offset = self.active_lifetimes.len() - parameter_count;
                        index
                            .checked_sub(offset)
                            .map_or(LifetimeBinding::Unresolved, LifetimeBinding::Parameter)
                    }
                    Some(binding) => binding,
                    None => LifetimeBinding::Unresolved,
                })
                .collect();
            arguments.push((position, bindings));
        }
        CallbackLifetimes {
            parameter_count,
            arguments: arguments.into(),
        }
    }

    fn callback_lifetimes_match(
        &self,
        contract: &CallbackLifetimes,
        selected: &StaticMachineArgument,
        required: &[TypeId],
        actual: &[StaticMachineArgument],
    ) -> bool {
        let applied = selected
            .application
            .as_deref()
            .map_or(&[][..], |application| &application.lifetime_arguments[..]);
        if applied.len() != contract.parameter_count
            || applied
                .iter()
                .any(|name| !self.is_lifetime_in_scope(name.as_str(self.ast)))
        {
            return false;
        }
        contract.arguments.iter().all(|(index, bindings)| {
            let Some(parameter) = required
                .get(*index)
                .and_then(|&ty| self.typed.type_pool.row(ty))
            else {
                return false;
            };
            if parameter.kind != TypeKind::GenericParam {
                return false;
            }
            let Some(subject) = actual.get(parameter.data_second as usize) else {
                return false;
            };
            let lifetimes = if let Some(application) = &subject.application {
                &application.lifetime_arguments[..]
            } else if subject.type_reference.is_valid()
                && let TypeReferenceNode::Generic {
                    lifetime_arguments, ..
                } = self
                    .ast
                    .type_references
                    .type_reference(subject.type_reference)
            {
                &lifetime_arguments[..]
            } else {
                return false;
            };
            bindings.len() == lifetimes.len()
                && bindings.iter().zip(lifetimes).all(|(binding, expected)| {
                    let selected = match binding {
                        LifetimeBinding::Parameter(index) => applied
                            .get(*index)
                            .and_then(|name| self.lifetime_binding(name.as_str(self.ast))),
                        other @ LifetimeBinding::Unresolved
                        | other @ LifetimeBinding::Static
                        | other @ LifetimeBinding::Inferred => Some(*other),
                    };
                    selected.is_some()
                        && selected == self.lifetime_binding(expected.as_str(self.ast))
                })
        })
    }
}

#[derive(Debug, Clone)]
pub(super) struct OpenedPackageState<'input> {
    pub(super) binder_name: &'input str,
    pub(super) witness_names: Vec<&'input str>,
    pub(super) witness_symbols: Vec<SymbolId>,
    pub(super) collection_root: Option<&'input str>,
    pub(super) dependent_locals: Vec<&'input str>,
    pub(super) invalidated: bool,
}
