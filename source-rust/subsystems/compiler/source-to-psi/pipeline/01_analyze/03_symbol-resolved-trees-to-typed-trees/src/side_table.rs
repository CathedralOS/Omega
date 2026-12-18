//! Additive zero-copy Stage 03 typing pass over frozen [`SyntaxTrees`] and [`ResolvedSideTable`].
//!
//! Mirrors `source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/`
//! (`type_declarations.omg` + `type_syntax.omg`): reads `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable)`
//! immutably without cloning any syntax nodes and populates [`TypedSideTable`] using pure dense `u32`
//! slot indices and flat sorted sparse tables (zero `HashMap`/`BTreeMap`).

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
    CapabilityContract, CapabilityContractKind, CapabilityDefinition, CapabilityMember,
    ConformanceItem, ConformanceMember, ConstDefinition, DataDefinition, DataMember,
    DomainDefinition, Item, ItemHandle, Machine, MeasureDefinition, ProofFact,
    PropositionDefinition, State, StateSignature, TraitDefinition, TypeAliasDefinition,
    TypeParameterKind,
};
use syntax_trees::statement::{
    StatementHandle, StatementNode, TransitionGuardNode, TransitionTargetNode,
};
use syntax_trees::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{
    CoercionEntry, CoercionKind, FieldApplicationEntry, FixedArrayExtent, REFERENCE_ACCESS_MUTABLE,
    REFERENCE_ACCESS_SHARED, TypeId, TypeKind, TypeRefusal, TypeRefusalKind, TypedSideTable,
    TypedSideTableCounts,
};

/// Shared by direct initializer checks and queries reached during Psi execution.
pub const LATE_CODE_LAYOUT_REASON: &str = "late native code-layout metadata is unavailable to same-product semantic constant, type, layout, or optimization evaluation";

mod generics;
mod refusals;
mod retained_custody;
use refusals::Destination;
#[cfg(test)]
mod tests;
mod visitors;

/// Zero-copy typed syntax program pairing a frozen [`SyntaxTrees`], its [`DenseSyntaxIndex`],
/// Stage 02's [`ResolvedSideTable`], and Stage 03's additive [`TypedSideTable`].
#[derive(Debug, Clone)]
pub struct TypedSyntaxProgram {
    refusal_messages: Vec<String>,
    pub ast: SyntaxTrees,
    pub dense_index: DenseSyntaxIndex,
    pub resolved: ResolvedSideTable,
    pub typed: TypedSideTable,
}

impl TypedSyntaxProgram {
    /// Moves a [`ResolvedSyntaxProgram`] into Stage 03 without copying any syntax nodes,
    /// populating [`TypedSideTable`] in place over its frozen [`DenseSyntaxIndex`].
    pub fn from_resolved_program(program: ResolvedSyntaxProgram) -> Self {
        let mut typer = new_typer(&program.ast, &program.dense_index, &program.side_table);
        typer.type_declarations();
        typer.type_bodies();
        let refusal_messages = typer.refusal_messages;
        let typed = typer.typed;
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
            | "macos_arm64"
            | "macos_x86_64"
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
pub fn type_resolved_syntax(
    ast: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
) -> TypedSideTable {
    let mut typer = new_typer(ast, dense_index, resolved);
    typer.type_declarations();
    typer.type_bodies();
    typer.typed
}

/// Only a member description may consume this judgment. Executable builds
/// require a fresh check of all declarations and bodies.
pub struct TypedMemberTypes(TypedSyntaxProgram);

impl TypedMemberTypes {
    pub fn declarations(&self) -> &TypedSyntaxProgram {
        &self.0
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
            _ => None,
        });
    for (reference, span) in domains.chain(references.iter().copied()) {
        if typer.lower_type_reference(reference, span).is_none() {
            typer.record_refusal(TypeRefusalKind::UndeclaredType, span, None, None);
        }
    }
    let typed = typer.typed;
    TypedMemberTypes(TypedSyntaxProgram {
        refusal_messages: typer.refusal_messages,
        ast,
        dense_index,
        resolved,
        typed,
    })
}

fn new_typer<'input>(
    ast: &'input SyntaxTrees,
    dense_index: &'input DenseSyntaxIndex,
    resolved: &'input ResolvedSideTable,
) -> SideTableTyper<'input> {
    let counts = compute_side_table_counts(dense_index, resolved);
    SideTableTyper {
        refusal_messages: Vec::new(),
        receiving: refusals::ReceivingContext::default(),
        ast,
        dense_index,
        resolved,
        typed: TypedSideTable::from_counts(counts),
        data_names: FlatFnvMap::new(),
        data_symbols_by_name: FlatStrFnvMap::new(),
        data_symbols_by_source_name: FlatStrFnvMap::new(),
        empty_data: Vec::new(),
        data_sources: FlatFnvMap::new(),
        machine_satisfies: Vec::new(),
        callback_applications: Vec::new(),
        const_param_callable_requirements: Vec::new(),
        data_fields: Vec::new(),
        data_field_by_name: FlatStrFnvMap::new(),
        data_field_by_position: FlatFnvMap::new(),
        data_variants: Vec::new(),
        data_variant_by_name: FlatStrFnvMap::new(),
        data_variant_by_ordinal: FlatFnvMap::new(),
        data_variant_counts: FlatFnvMap::new(),
        generic_params: Vec::new(),
        active_generic_params: Vec::new(),
        type_aliases: FlatFnvMap::new(),
        active_alias_stack: Vec::new(),
        active_const_param_values: Vec::new(),
        type_argument_depth: 0,
        type_argument_owner: None,
        conformance_owners: Vec::new(),
        attached_methods: Vec::new(),
        active_machine_states: Vec::new(),
        local_bindings: Vec::new(),
        trait_schemas: Vec::new(),
        trait_schema_by_symbol: FlatFnvMap::new(),
        conformance_keys: Vec::new(),
        conformance_member_types: Vec::new(),
        domain_carrier_types: FlatFnvMap::new(),
        owner_lifetime_counts: FlatFnvMap::new(),
        active_lifetimes: Vec::new(),
        state_parameter_lifetimes: Vec::new(),
        state_binding_type_refs: Vec::new(),
        state_return_lifetime: None,
        state_return_type_ref: TypeReferenceHandle::invalid(),
        state_return_has_declared_lifetime: false,
        const_values_by_symbol: vec![None; counts.symbol_count],
        const_symbols: vec![false; counts.symbol_count],
        inferred_constants: Vec::new(),
        constant_depth: 0,
        case_type_equations: Vec::new(),
        active_type_equations: Vec::new(),
        active_match_variants: Vec::new(),
        state_domain_constraints: Vec::new(),
        top_level_machines: Vec::new(),
        top_level_machine_by_source_name: FlatStrFnvMap::new(),
        top_level_machine_by_name: FlatStrFnvMap::new(),
        top_level_machine_by_symbol: FlatFnvMap::new(),
        in_contract: false,
    }
}

/// Zero-copy Stage 03 entry point moving a [`ResolvedSyntaxProgram`] into a [`TypedSyntaxProgram`].
pub fn type_resolved_syntax_program(program: ResolvedSyntaxProgram) -> TypedSyntaxProgram {
    TypedSyntaxProgram::from_resolved_program(program)
}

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

#[derive(Debug, Clone)]
struct DataFieldEntry<'input> {
    owner_symbol: u32,
    field_index: u32,
    field_name: &'input str,
    field_type: TypeId,
}

#[derive(Debug, Clone)]
struct VariantPayloadField<'input> {
    field_index: u32,
    field_name: &'input str,
    field_type: TypeId,
}

#[derive(Debug, Clone)]
struct DataVariantEntry<'input> {
    owner_symbol: u32,
    variant_name: &'input str,
    fields: Vec<VariantPayloadField<'input>>,
}

#[derive(Debug, Clone)]
struct AttachedMethodEntry {
    owner_symbol: u32,
    method_name: String,
    method_symbol: Option<SymbolId>,
    signature_type: TypeId,
    generic_owner_symbol: Option<u32>,
}

#[derive(Debug, Clone, Copy)]
struct TypeAliasEntry {
    symbol_id: u32,
    expansion_reference: TypeReferenceHandle,
}

#[derive(Debug, Clone)]
struct LocalBindingEntry {
    symbol_id: Option<SymbolId>,
    name_text: String,
    type_id: TypeId,
    domain: Option<SymbolId>,
    is_parameter: bool,
}

#[derive(Debug, Clone)]
struct TraitMethodEntry {
    id: typed_trees::side_table::TraitMethodId,
    name: String,
    signature_handle: syntax_trees::item::StateSignatureHandle,
    signature_type: TypeId,
    method_generic_owner: u32,
    parameter_domains: Vec<Option<SymbolId>>,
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

struct ConformanceMethod {
    conformance_symbol: u32,
    inherited: Option<InheritedMethod>,
    name: String,
    signature: TypeId,
    effects: MethodEffects,
}

#[derive(Debug, Clone)]
struct TraitSchemaEntry {
    symbol_id: u32,
    name: String,
    type_param_count: u32,
    lifetime_param_count: u32,
    declaration: ItemHandle,
    is_refinement: bool,
    parent_traits: Vec<SymbolId>,
    parent_applications: Vec<TypeId>,
    refined_application: Option<TypeId>,
    const_param_trait_requirements: Vec<(u32, SymbolId)>,
    methods: Vec<TraitMethodEntry>,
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
    arguments: Vec<(usize, Vec<LifetimeBinding>)>,
}

#[derive(Debug, Clone)]
struct ConformanceKeyEntry {
    lifetimes: CallbackLifetimes,
    trait_symbol: u32,
    alias_symbol: Option<SymbolId>,
    argument_types: Vec<TypeId>,
}

#[derive(Debug, Clone)]
struct CaseTypeEquationEntry {
    owner_symbol: u32,
    variant_name: String,
    param_index: u32,
    concrete_type: TypeId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CanonicalLifetime {
    Outer(usize),
    Binder(usize),
    Named(String),
    Elided,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CanonicalBinderType {
    Unit,
    OuterTypeParam(usize),
    Lowered(TypeId),
    Named(String),
    Reference {
        access: ReferenceAccess,
        lifetime: CanonicalLifetime,
        referee: Box<CanonicalBinderType>,
    },
    Slice(Box<CanonicalBinderType>),
    FixedArray {
        element: Box<CanonicalBinderType>,
        length: Option<usize>,
    },
    Generic {
        base: String,
        lifetimes: Vec<CanonicalLifetime>,
        arguments: Vec<CanonicalBinderType>,
    },
    Other,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CanonicalCallableBinder {
    binder_lifetime_count: usize,
    parameters: Vec<CanonicalBinderType>,
    return_type: CanonicalBinderType,
}

struct SideTableTyper<'input> {
    refusal_messages: Vec<String>,
    receiving: refusals::ReceivingContext<'input>,
    ast: &'input SyntaxTrees,
    dense_index: &'input DenseSyntaxIndex,
    resolved: &'input ResolvedSideTable,
    typed: TypedSideTable,
    data_names: FlatFnvMap<u32, &'input str>,
    data_symbols_by_name: FlatStrFnvMap<'input, Option<u32>>,
    data_symbols_by_source_name: FlatStrFnvMap<'input, Option<u32>>,
    /// Nominal declarations whose default domain directly requires false.
    empty_data: Vec<TypeId>,
    data_sources: FlatFnvMap<u32, SourceId>,
    machine_satisfies: Vec<(SymbolId, SymbolId, String, Vec<TypeId>, CallbackLifetimes)>,
    callback_applications: Vec<(TypeReferenceHandle, Vec<TypeId>)>,
    const_param_callable_requirements: Vec<(
        u32,
        u32,
        typed_trees::side_table::TraitMethodId,
        Vec<TypeId>,
    )>,
    data_fields: Vec<DataFieldEntry<'input>>,
    data_field_by_name: FlatStrFnvMap<'input, (u32, TypeId)>,
    data_field_by_position: FlatFnvMap<(u32, u32), (u32, TypeId)>,
    data_variants: Vec<DataVariantEntry<'input>>,
    data_variant_by_name: FlatStrFnvMap<'input, usize>,
    data_variant_by_ordinal: FlatFnvMap<(u32, u32), usize>,
    data_variant_counts: FlatFnvMap<u32, u32>,
    generic_params: Vec<GenericParamEntry>,
    active_generic_params: Vec<ActiveGenericParam>,
    type_aliases: FlatFnvMap<u32, TypeReferenceHandle>,
    active_alias_stack: Vec<u32>,
    active_const_param_values: Vec<(SymbolId, u64)>,
    type_argument_depth: usize,
    type_argument_owner: Option<u32>,
    conformance_owners: Vec<u32>,
    attached_methods: Vec<AttachedMethodEntry>,
    active_machine_states: Vec<(&'input str, TypeId)>,
    local_bindings: Vec<LocalBindingEntry>,
    trait_schemas: Vec<TraitSchemaEntry>,
    trait_schema_by_symbol: FlatFnvMap<u32, usize>,
    conformance_keys: Vec<ConformanceKeyEntry>,
    conformance_member_types: Vec<ConformanceMethod>,
    domain_carrier_types: FlatFnvMap<u32, TypeId>,
    owner_lifetime_counts: FlatFnvMap<u32, u32>,
    active_lifetimes: Vec<&'input str>,
    state_parameter_lifetimes: Vec<(&'input str, Option<LifetimeBinding>)>,
    state_binding_type_refs: Vec<(&'input str, TypeReferenceHandle)>,
    state_return_lifetime: Option<LifetimeBinding>,
    state_return_type_ref: TypeReferenceHandle,
    state_return_has_declared_lifetime: bool,
    const_values_by_symbol: Vec<Option<u64>>,
    const_symbols: Vec<bool>,
    inferred_constants: Vec<(SymbolId, ItemHandle, bool)>,
    constant_depth: usize,
    case_type_equations: Vec<CaseTypeEquationEntry>,
    active_type_equations: Vec<(TypeId, TypeId)>,
    active_match_variants: Vec<(u32, String)>,
    state_domain_constraints: Vec<(u32, u32, Vec<TypeId>)>,
    top_level_machines: Vec<(SourceId, &'input str, Option<SymbolId>, TypeId)>,
    top_level_machine_by_source_name: FlatStrFnvMap<'input, usize>,
    top_level_machine_by_name: FlatStrFnvMap<'input, usize>,
    top_level_machine_by_symbol: FlatFnvMap<u32, usize>,
    in_contract: bool,
}

impl<'input> SideTableTyper<'input> {
    fn is_never_type(&self, type_id: TypeId) -> bool {
        type_id == TypeId::NEVER || self.empty_data.contains(&type_id)
    }

    fn unify_binary_types(&self, left: TypeId, right: TypeId) -> Option<TypeId> {
        if let Some(unified) = self.typed.type_pool.unify_types(left, right) {
            return Some(unified);
        }
        match (
            self.typed.type_pool.kind(left),
            self.typed.type_pool.kind(right),
        ) {
            (Some(TypeKind::Float), Some(TypeKind::UntypedInt)) => Some(left),
            (Some(TypeKind::UntypedInt), Some(TypeKind::Float)) => Some(right),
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
            self.generic_params.iter().any(|entry| {
                entry.owner_symbol == active.owner_symbol
                    && entry.param_index == active.param_index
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
        self.refusal_messages.push(message);
        self.typed.record_refusal(TypeRefusal {
            kind,
            span,
            expected_type,
            found_type,
        });
    }

    fn bind_symbol_type(&mut self, symbol: SymbolId, type_id: TypeId) {
        let slot = symbol.zero_based_index();
        self.typed.symbol_types.ensure_slot_capacity(slot + 1);
        if self.typed.sym_storage_usage.len() <= slot {
            self.typed.sym_storage_usage.resize(slot + 1, 0);
        }
        let _ = self.typed.bind_symbol_type(slot as u32, type_id);
    }

    fn unwrap_layout_storage_value_type(&self, ty: TypeId) -> Option<TypeId> {
        let row = self.typed.type_pool.row(ty)?;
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
        let args = self
            .typed
            .type_pool
            .arguments_slice(row.data_second, row.data_third);
        TypeId::new(*args.first()?)
    }

    fn symbol_type(&self, symbol: SymbolId) -> Option<TypeId> {
        self.typed.symbol_type(symbol.zero_based_index() as u32)
    }

    fn record_data_name(&mut self, symbol_id: u32, name: &'input str, source: Option<SourceId>) {
        if self.data_names.insert(symbol_id, name).is_none() {
            match self.data_symbols_by_name.get_mut(0, name) {
                None => {
                    self.data_symbols_by_name.insert(0, name, Some(symbol_id));
                }
                Some(slot) => {
                    if *slot != Some(symbol_id) {
                        *slot = None;
                    }
                }
            }
        }
        let resolved_source = source.or_else(|| self.data_sources.get(symbol_id).copied());
        if let Some(src) = source {
            self.data_sources.insert(symbol_id, src);
        }
        if let Some(src) = resolved_source {
            match self.data_symbols_by_source_name.get_mut(src.0 as u32, name) {
                None => {
                    self.data_symbols_by_source_name
                        .insert(src.0 as u32, name, Some(symbol_id));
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
        self.data_field_by_name.insert(
            entry.owner_symbol,
            entry.field_name,
            (entry.field_index, entry.field_type),
        );
        self.data_field_by_position.insert(
            (entry.owner_symbol, entry.field_index),
            (entry.field_index, entry.field_type),
        );
        self.data_fields.push(entry);
    }

    #[inline]
    fn lookup_data_field_by_name(
        &self,
        owner_symbol: u32,
        field_name: &str,
    ) -> Option<(u32, TypeId)> {
        self.data_field_by_name
            .get(owner_symbol, field_name)
            .copied()
    }

    #[inline]
    fn lookup_data_field_by_position(
        &self,
        owner_symbol: u32,
        position: u32,
    ) -> Option<(u32, TypeId)> {
        self.data_field_by_position
            .get((owner_symbol, position))
            .copied()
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
            arguments,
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
                        other => Some(*other),
                    };
                    selected.is_some()
                        && selected == self.lifetime_binding(expected.as_str(self.ast))
                })
        })
    }

    // A closed index supplier may have a single unconditional result. Never
    // infer a value from the supplier's return type or the spelling of a call.
    fn integer_supplier_exit(
        &self,
        handle: ExpressionHandle,
    ) -> Option<&syntax_trees::statement::TableTransition> {
        let ExpressionNode::Call(call) = self.ast.expressions.expression(handle) else {
            return None;
        };
        if !call.callee.is_valid()
            || !call.arguments.is_empty()
            || !call.machine_arguments.is_empty()
        {
            return None;
        }
        let symbol = self
            .resolved
            .expression_symbol(self.dense_index, handle)
            .or_else(|| {
                self.resolved
                    .expression_symbol(self.dense_index, call.callee)
            })?;
        let item = self
            .ast
            .roots
            .items
            .iter()
            .copied()
            .find(|&item| self.resolved.item_symbol(self.dense_index, item) == Some(symbol))?;
        let Item::Machine(machine) = self.ast.items.item(item) else {
            return None;
        };
        let &[state] = self.ast.items.state_handles(machine.states) else {
            return None;
        };
        let state = self.ast.items.state(state);
        if !state.parameters.is_empty()
            || !machine.type_parameters.is_empty()
            || !state.return_type.is_valid()
            || !matches!(self.ast.type_references.type_reference(state.return_type),
                TypeReferenceNode::Named(name) if name.as_str(self.ast) == "u64")
        {
            return None;
        }
        let &[statement] = self.ast.items.statements(state.statements) else {
            return None;
        };
        let StatementNode::Transition(transfer) = self.ast.statements.statement(statement) else {
            return None;
        };
        if matches!(
            transfer.exit,
            syntax_trees::statement::TransitionExit::Ordinary
        ) && (!machine.contracts.is_empty() || !state.contracts.is_empty())
        {
            return None;
        }
        (matches!(transfer.guard, TransitionGuardNode::Always)
            && transfer.patterns.is_empty()
            && !transfer.continuation.is_valid())
        .then_some(transfer)
    }

    fn eval_const_u64_machine_call(
        &self,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        depth: usize,
    ) -> Option<u64> {
        if depth >= 32
            || !call.callee.is_valid()
            || !call.arguments.is_empty()
            || !call.machine_arguments.is_empty()
        {
            return None;
        }
        let symbol = self
            .resolved
            .expression_symbol(self.dense_index, handle)
            .or_else(|| {
                self.resolved
                    .expression_symbol(self.dense_index, call.callee)
            })?;
        let item = self
            .ast
            .roots
            .items
            .iter()
            .copied()
            .find(|&item| self.resolved.item_symbol(self.dense_index, item) == Some(symbol))?;
        let Item::Machine(machine) = self.ast.items.item(item) else {
            return None;
        };
        if !machine.type_parameters.is_empty() || !machine.contracts.is_empty() {
            return None;
        }
        let &[state_handle] = self.ast.items.state_handles(machine.states) else {
            return None;
        };
        let state = self.ast.items.state(state_handle);
        if !state.parameters.is_empty()
            || !state.contracts.is_empty()
            || !state.return_type.is_valid()
            || !matches!(
                self.ast.type_references.type_reference(state.return_type),
                TypeReferenceNode::Named(name) if name.as_str(self.ast) == "u64"
            )
        {
            return None;
        }
        let statements = self.ast.items.statements(state.statements);
        let (&last_stmt, prefix) = statements.split_last()?;
        let StatementNode::Transition(transfer) = self.ast.statements.statement(last_stmt) else {
            return None;
        };
        if !matches!(
            transfer.exit,
            syntax_trees::statement::TransitionExit::Ordinary
        ) || !matches!(transfer.guard, TransitionGuardNode::Always)
            || !transfer.patterns.is_empty()
            || transfer.continuation.is_valid()
            || !transfer.target.is_valid()
        {
            return None;
        }
        let TransitionTargetNode::Value(result_expr) =
            self.ast.statements.transition_target(transfer.target)
        else {
            return None;
        };
        let mut local_types: Vec<(SymbolId, TypeReferenceHandle)> = Vec::new();
        for &stmt_handle in prefix {
            let StatementNode::LocalData(local) = self.ast.statements.statement(stmt_handle) else {
                return None;
            };
            if local.type_reference.is_valid() {
                let symbol = self.resolved.local_symbol(self.dense_index, stmt_handle)?;
                local_types.push((symbol, local.type_reference));
            }
        }
        self.eval_const_u64_with_locals(*result_expr, &local_types, depth + 1)
    }

    fn eval_const_u64_with_locals(
        &self,
        handle: ExpressionHandle,
        local_types: &[(SymbolId, TypeReferenceHandle)],
        depth: usize,
    ) -> Option<u64> {
        if !handle.is_valid() || depth >= 32 {
            return None;
        }
        if let ExpressionNode::Member(member) = self.ast.expressions.expression(handle)
            && member.member.as_str(self.ast) == "length"
        {
            return self.eval_const_array_length_of_expr(member.receiver, local_types, depth + 1);
        }
        self.eval_const_u64(handle, depth + 1)
    }

    fn eval_const_array_length_of_expr(
        &self,
        handle: ExpressionHandle,
        local_types: &[(SymbolId, TypeReferenceHandle)],
        depth: usize,
    ) -> Option<u64> {
        if !handle.is_valid() || depth >= 32 {
            return None;
        }
        let (type_ref, subst) = self.resolve_const_expr_type_ref(handle, local_types, depth + 1)?;
        let TypeReferenceNode::FixedArray { length, .. } =
            self.ast.type_references.type_reference(type_ref)
        else {
            return None;
        };
        match length {
            FixedArrayLength::Literal(count) => Some(*count as u64),
            FixedArrayLength::ConstParameter(_) => {
                let symbol = self.resolved.type_symbol(self.dense_index, type_ref)?;
                if let Some(value) = self.const_value_for_symbol(symbol) {
                    return Some(value);
                }
                let arg_ref = subst
                    .iter()
                    .find(|(parameter, _)| *parameter == symbol)
                    .map(|(_, arg)| *arg)?;
                match self.ast.type_references.type_reference(arg_ref) {
                    TypeReferenceNode::ConstExpression(expr) => {
                        self.eval_const_u64(*expr, depth + 1)
                    }
                    _ => None,
                }
            }
            FixedArrayLength::Expression(expr_ref) => {
                match self.ast.type_references.type_reference(*expr_ref) {
                    TypeReferenceNode::ConstExpression(expr) => {
                        self.eval_const_u64(*expr, depth + 1)
                    }
                    _ => None,
                }
            }
            FixedArrayLength::ConstCall(_) => None,
        }
    }

    fn resolve_const_expr_type_ref(
        &self,
        handle: ExpressionHandle,
        local_types: &[(SymbolId, TypeReferenceHandle)],
        depth: usize,
    ) -> Option<(TypeReferenceHandle, Vec<(SymbolId, TypeReferenceHandle)>)> {
        if !handle.is_valid() || depth >= 32 {
            return None;
        }
        match self.ast.expressions.expression(handle) {
            ExpressionNode::Name { .. } => {
                let symbol = self.resolved.expression_symbol(self.dense_index, handle)?;
                let &(_, type_ref) = local_types.iter().find(|(local, _)| *local == symbol)?;
                Some((type_ref, Vec::new()))
            }
            ExpressionNode::Member(member) => {
                let (owner_ref, _) =
                    self.resolve_const_expr_type_ref(member.receiver, local_types, depth + 1)?;
                let (owner_sym, arg_handles) =
                    match self.ast.type_references.type_reference(owner_ref) {
                        TypeReferenceNode::Named(_) => (
                            self.resolved.type_symbol(self.dense_index, owner_ref)?,
                            &[][..],
                        ),
                        TypeReferenceNode::Generic { arguments, .. } => (
                            self.resolved.type_symbol(self.dense_index, owner_ref)?,
                            self.ast.type_references.type_reference_handles(*arguments),
                        ),
                        _ => return None,
                    };
                let data_item = self.ast.roots.items.iter().copied().find(|&item| {
                    self.resolved.item_symbol(self.dense_index, item) == Some(owner_sym)
                })?;
                let Item::Data(data_def) = self.ast.items.item(data_item) else {
                    return None;
                };
                let field_name = member.member.as_str(self.ast);
                let field_type = self
                    .ast
                    .items
                    .data_members(data_def.members)
                    .iter()
                    .find_map(|m| match m {
                        DataMember::Field(field) if field.name.as_str(self.ast) == field_name => {
                            Some(field.type_reference)
                        }
                        _ => None,
                    })?;
                let subst: Vec<(SymbolId, TypeReferenceHandle)> = self
                    .ast
                    .items
                    .type_parameters(data_def.type_parameters)
                    .iter()
                    .zip(arg_handles.iter())
                    .filter_map(|(parameter, &argument)| {
                        Some((
                            self.resolved
                                .parameter_symbol(parameter.name.source_span())?,
                            argument,
                        ))
                    })
                    .collect();
                Some((field_type, subst))
            }
            _ => None,
        }
    }

    fn const_value_for_symbol(&self, symbol: SymbolId) -> Option<u64> {
        self.const_values_by_symbol
            .get(symbol.zero_based_index())
            .copied()
            .flatten()
    }

    fn const_parameter(&self, symbol: SymbolId) -> Option<&ActiveGenericParam> {
        self.active_generic_params
            .iter()
            .find(|entry| entry.is_const && entry.param_symbol == Some(symbol))
    }

    fn eval_const_u64(&self, handle: ExpressionHandle, depth: usize) -> Option<u64> {
        self.fold_const_u64(handle, depth).ok().flatten()
    }

    // A symbolic extent may be resolved by a later substitution. A known
    // overflow must survive folding even when nested in a larger expression.
    fn fold_const_u64(
        &self,
        handle: ExpressionHandle,
        depth: usize,
    ) -> Result<Option<u64>, SourceSpan> {
        if !handle.is_valid() || depth >= 32 {
            return Ok(None);
        }
        Ok(match self.ast.expressions.expression(handle) {
            ExpressionNode::Integer(literal) => literal.value_u64(),
            ExpressionNode::Call(call) => {
                if let Some(transfer) = self.integer_supplier_exit(handle)
                    && matches!(
                        transfer.exit,
                        syntax_trees::statement::TransitionExit::Ordinary
                    )
                    && transfer.target.is_valid()
                    && let TransitionTargetNode::Value(value) =
                        self.ast.statements.transition_target(transfer.target)
                    && let ExpressionNode::Integer(literal) =
                        self.ast.expressions.expression(*value)
                {
                    return Ok(literal.value_u64());
                }
                self.eval_const_u64_machine_call(handle, call, depth + 1)
            }
            ExpressionNode::Name { .. } => {
                // A missing binding or a dependency still waiting to fold has no value yet.
                let Some(symbol) = self.resolved.expression_symbol(self.dense_index, handle) else {
                    return Ok(None);
                };
                self.const_value_for_symbol(symbol).or_else(|| {
                    self.active_const_param_values
                        .iter()
                        .find_map(|&(parameter, value)| (parameter == symbol).then_some(value))
                })
            }
            ExpressionNode::Binary(binary) => {
                let Some(left) = self.fold_const_u64(binary.left, depth + 1)? else {
                    return Ok(None);
                };
                let Some(right) = self.fold_const_u64(binary.right, depth + 1)? else {
                    return Ok(None);
                };
                let checked = |value: Option<u64>| {
                    if value.is_none()
                        && binary.policy == numerics::arithmetic::ArithmeticDomain::Exact
                    {
                        Err(self.ast.expressions.source_span(handle))
                    } else {
                        Ok(value)
                    }
                };
                match binary.operator {
                    BinaryOperator::Add => checked(left.checked_add(right))?,
                    BinaryOperator::Subtract => checked(left.checked_sub(right))?,
                    BinaryOperator::Multiply => checked(left.checked_mul(right))?,
                    BinaryOperator::Divide => left.checked_div(right),
                    BinaryOperator::Modulo => left.checked_rem(right),
                    BinaryOperator::BitwiseAnd => Some(left & right),
                    BinaryOperator::BitwiseOr => Some(left | right),
                    BinaryOperator::BitwiseXor => Some(left ^ right),
                    BinaryOperator::ShiftLeft => u32::try_from(right)
                        .ok()
                        .and_then(|shift| left.checked_shl(shift)),
                    BinaryOperator::ShiftRight => u32::try_from(right)
                        .ok()
                        .and_then(|shift| left.checked_shr(shift)),
                    _ => None,
                }
            }
            ExpressionNode::Cast(cast) => self.fold_const_u64(cast.value, depth + 1)?,
            ExpressionNode::Block(block) => {
                if self
                    .ast
                    .statements
                    .block_statements(block.statements)
                    .is_empty()
                    && block.tail.is_valid()
                {
                    self.fold_const_u64(block.tail, depth + 1)?
                } else {
                    None
                }
            }
            _ => None,
        })
    }

    fn expression_references_const_generic_param(
        &self,
        handle: ExpressionHandle,
        depth: usize,
    ) -> bool {
        if !handle.is_valid() || depth >= 32 {
            return false;
        }
        match self.ast.expressions.expression(handle) {
            ExpressionNode::Name { .. } => self
                .resolved
                .expression_symbol(self.dense_index, handle)
                .and_then(|symbol| self.const_parameter(symbol))
                .is_some(),
            ExpressionNode::Binary(binary) => {
                self.expression_references_const_generic_param(binary.left, depth + 1)
                    || self.expression_references_const_generic_param(binary.right, depth + 1)
            }
            ExpressionNode::Cast(cast) => {
                self.expression_references_const_generic_param(cast.value, depth + 1)
            }
            ExpressionNode::Unary(unary) => {
                self.expression_references_const_generic_param(unary.operand, depth + 1)
            }
            ExpressionNode::Call(_) => true,
            _ => false,
        }
    }

    fn is_generic_width_integer(&self, ty: TypeId) -> Option<u32> {
        let row = self.typed.type_pool.row(ty)?;
        if row.kind != TypeKind::GenericInstance || row.data_third != 1 {
            return None;
        }
        let name = self.data_names.get(row.data_first).copied()?;
        match name {
            "u" => Some(0),
            "i" => Some(1),
            _ => None,
        }
    }

    fn collect_case_type_equations_from_expression(
        &mut self,
        owner_symbol: u32,
        expr: ExpressionHandle,
        depth: usize,
    ) {
        if !expr.is_valid() || depth >= 16 {
            return;
        }
        let ExpressionNode::Binary(binary) = self.ast.expressions.expression(expr) else {
            return;
        };
        match binary.operator {
            BinaryOperator::Or => {
                self.collect_case_type_equations_from_expression(
                    owner_symbol,
                    binary.left,
                    depth + 1,
                );
                self.collect_case_type_equations_from_expression(
                    owner_symbol,
                    binary.right,
                    depth + 1,
                );
            }
            BinaryOperator::And => {
                let mut variant_name: Option<String> = None;
                let mut equations: Vec<(u32, TypeId)> = Vec::new();
                self.collect_conjunction_parts(
                    owner_symbol,
                    expr,
                    &mut variant_name,
                    &mut equations,
                    0,
                );
                if let Some(var_name) = variant_name {
                    for (param_index, concrete_type) in equations {
                        self.case_type_equations.push(CaseTypeEquationEntry {
                            owner_symbol,
                            variant_name: var_name.clone(),
                            param_index,
                            concrete_type,
                        });
                    }
                }
            }
            _ => {}
        }
    }

    fn collect_conjunction_parts(
        &mut self,
        owner_symbol: u32,
        expr: ExpressionHandle,
        variant_name: &mut Option<String>,
        equations: &mut Vec<(u32, TypeId)>,
        depth: usize,
    ) {
        if !expr.is_valid() || depth >= 16 {
            return;
        }
        match self.ast.expressions.expression(expr) {
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And => {
                self.collect_conjunction_parts(
                    owner_symbol,
                    binary.left,
                    variant_name,
                    equations,
                    depth + 1,
                );
                self.collect_conjunction_parts(
                    owner_symbol,
                    binary.right,
                    variant_name,
                    equations,
                    depth + 1,
                );
            }
            ExpressionNode::Membership(membership) => {
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(membership.value)
                    && self
                        .ast
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                        .is_some_and(|ident| ident.as_str(self.ast) == "self")
                    && let Some(domain_leaf) = self
                        .ast
                        .expressions
                        .identifier_path_members(membership.domain)
                        .last()
                {
                    *variant_name = Some(domain_leaf.as_str(self.ast).to_owned());
                }
            }
            ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::Equal => {
                let left_name = self.simple_identifier_text(binary.left);
                let right_name = self.simple_identifier_text(binary.right);
                if let (Some(left), Some(right)) = (left_name, right_name) {
                    if let Some(param_index) = self
                        .generic_params
                        .iter()
                        .find(|entry| {
                            entry.owner_symbol == owner_symbol && entry.param_name == left
                        })
                        .map(|entry| entry.param_index)
                        && let Some(concrete) =
                            builtin_type_from_name(&mut self.typed.type_pool, right)
                    {
                        equations.push((param_index, concrete));
                    } else if let Some(param_index) = self
                        .generic_params
                        .iter()
                        .find(|entry| {
                            entry.owner_symbol == owner_symbol && entry.param_name == right
                        })
                        .map(|entry| entry.param_index)
                        && let Some(concrete) =
                            builtin_type_from_name(&mut self.typed.type_pool, left)
                    {
                        equations.push((param_index, concrete));
                    }
                }
            }
            _ => {}
        }
    }

    fn simple_identifier_text(&self, expr: ExpressionHandle) -> Option<&'input str> {
        match self.ast.expressions.expression(expr) {
            ExpressionNode::Name { members, .. } => {
                let idents = self.ast.expressions.identifier_path_members(*members);
                (idents.len() == 1).then(|| idents[0].as_str(self.ast))
            }
            ExpressionNode::TypeExpression(type_ref) => {
                if let TypeReferenceNode::Named(ident) =
                    self.ast.type_references.type_reference(*type_ref)
                {
                    Some(ident.as_str(self.ast))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn types_compatible_with_generic_expected(
        &self,
        expected_ty: TypeId,
        actual_ty: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        if expected_ty == actual_ty
            || self.is_generic_parameter_type(expected_ty)
            || self
                .typed
                .type_pool
                .types_compatible(expected_ty, actual_ty)
        {
            return true;
        }
        let (Some(exp_row), Some(act_row)) = (
            self.typed.type_pool.row(expected_ty),
            self.typed.type_pool.row(actual_ty),
        ) else {
            return false;
        };
        match (exp_row.kind, act_row.kind) {
            (TypeKind::Reference, TypeKind::Reference)
                if exp_row.data_second == act_row.data_second
                    || (exp_row.data_second == REFERENCE_ACCESS_SHARED
                        && act_row.data_second == REFERENCE_ACCESS_MUTABLE) =>
            {
                match (
                    TypeId::new(exp_row.data_first),
                    TypeId::new(act_row.data_first),
                ) {
                    (Some(exp_inner), Some(act_inner)) => {
                        self.types_compatible_with_generic_expected(exp_inner, act_inner, depth + 1)
                    }
                    _ => false,
                }
            }
            (TypeKind::Machine, TypeKind::Machine)
                if exp_row.data_second == act_row.data_second =>
            {
                let exp_params = self
                    .typed
                    .type_pool
                    .arguments_slice(exp_row.data_first, exp_row.data_second);
                let act_params = self
                    .typed
                    .type_pool
                    .arguments_slice(act_row.data_first, act_row.data_second);
                let params_ok = exp_params
                    .iter()
                    .zip(act_params.iter())
                    .all(
                        |(&e_raw, &a_raw)| match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                            (Some(e), Some(a)) => {
                                self.types_compatible_with_generic_expected(e, a, depth + 1)
                            }
                            _ => false,
                        },
                    );
                let ret_ok = match (
                    TypeId::new(exp_row.data_third),
                    TypeId::new(act_row.data_third),
                ) {
                    (Some(e), Some(a)) => {
                        self.types_compatible_with_generic_expected(e, a, depth + 1)
                    }
                    _ => false,
                };
                params_ok && ret_ok
            }
            (TypeKind::GenericInstance, TypeKind::GenericInstance)
                if exp_row.data_first == act_row.data_first
                    && exp_row.data_third == act_row.data_third =>
            {
                let exp_args = self
                    .typed
                    .type_pool
                    .arguments_slice(exp_row.data_second, exp_row.data_third);
                let act_args = self
                    .typed
                    .type_pool
                    .arguments_slice(act_row.data_second, act_row.data_third);
                exp_args
                    .iter()
                    .zip(act_args.iter())
                    .all(|(&e_raw, &a_raw)| {
                        e_raw == a_raw
                            || match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                                (Some(e), Some(a)) => {
                                    self.types_compatible_with_generic_expected(e, a, depth + 1)
                                }
                                _ => false,
                            }
                    })
            }
            _ => false,
        }
    }

    fn push_case_type_equations_for_variant(&mut self, subject_type: TypeId, variant_name: &str) {
        let carrier = self.typed.type_pool.peel_references(subject_type);
        let Some(row) = self.typed.type_pool.row(carrier) else {
            return;
        };
        if row.kind == TypeKind::GenericInstance {
            let owner_symbol = row.data_first;
            let type_args = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            let matches: Vec<(TypeId, TypeId)> = self
                .case_type_equations
                .iter()
                .filter(|entry| {
                    entry.owner_symbol == owner_symbol && entry.variant_name == variant_name
                })
                .filter_map(|entry| {
                    type_args
                        .get(entry.param_index as usize)
                        .copied()
                        .and_then(TypeId::new)
                        .map(|arg_ty| (arg_ty, entry.concrete_type))
                })
                .collect();
            self.active_type_equations.extend(matches);
        } else if row.kind == TypeKind::Data {
            let base_owner = row.data_first;
            let mut matches = Vec::new();
            for (constrained_owner, domain_sym, domain_args) in &self.state_domain_constraints {
                if *constrained_owner != base_owner {
                    continue;
                }
                for entry in &self.case_type_equations {
                    if entry.owner_symbol == *domain_sym
                        && entry.variant_name == variant_name
                        && let Some(&arg_ty) = domain_args.get(entry.param_index as usize)
                    {
                        matches.push((arg_ty, entry.concrete_type));
                    }
                }
            }
            self.active_type_equations.extend(matches);
        }
    }

    fn reference_lifetime_name(&self, type_ref: TypeReferenceHandle) -> Option<&str> {
        if !type_ref.is_valid() {
            return None;
        }
        match self.ast.type_references.type_reference(type_ref) {
            TypeReferenceNode::Reference {
                lifetime: Some(ident),
                ..
            } => Some(ident.as_str(self.ast)),
            _ => None,
        }
    }

    fn reference_lifetime(&self, type_ref: TypeReferenceHandle) -> Option<LifetimeBinding> {
        self.lifetime_binding(self.reference_lifetime_name(type_ref)?)
    }

    fn signatures_compatible(&self, expected_sig: TypeId, actual_sig: TypeId) -> bool {
        self.types_compatible_for_conformance(expected_sig, actual_sig, 0)
    }

    fn types_compatible_for_conformance(
        &self,
        expected_ty: TypeId,
        actual_ty: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 12 {
            return false;
        }
        if expected_ty == actual_ty
            || self
                .typed
                .type_pool
                .types_compatible(expected_ty, actual_ty)
        {
            return true;
        }
        let (Some(exp_row), Some(act_row)) = (
            self.typed.type_pool.row(expected_ty),
            self.typed.type_pool.row(actual_ty),
        ) else {
            return false;
        };
        match (exp_row.kind, act_row.kind) {
            // Alpha-renamed method-level generic parameters at the same parameter position match.
            (TypeKind::GenericParam, TypeKind::GenericParam) => {
                exp_row.data_second == act_row.data_second
            }
            (TypeKind::Reference, TypeKind::Reference)
                if exp_row.data_second == act_row.data_second =>
            {
                match (
                    TypeId::new(exp_row.data_first),
                    TypeId::new(act_row.data_first),
                ) {
                    (Some(exp_inner), Some(act_inner)) => {
                        self.types_compatible_for_conformance(exp_inner, act_inner, depth + 1)
                    }
                    _ => false,
                }
            }
            (TypeKind::Slice, TypeKind::Slice) | (TypeKind::Array, TypeKind::Array) => {
                match (
                    TypeId::new(exp_row.data_first),
                    TypeId::new(act_row.data_first),
                ) {
                    (Some(exp_elem), Some(act_elem)) => {
                        self.types_compatible_for_conformance(exp_elem, act_elem, depth + 1)
                    }
                    _ => false,
                }
            }
            (TypeKind::GenericInstance, TypeKind::GenericInstance)
                if exp_row.data_first == act_row.data_first
                    && exp_row.data_third == act_row.data_third =>
            {
                let owner_sym = exp_row.data_first;
                let exp_args = self
                    .typed
                    .type_pool
                    .arguments_slice(exp_row.data_second, exp_row.data_third);
                let act_args = self
                    .typed
                    .type_pool
                    .arguments_slice(act_row.data_second, act_row.data_third);
                exp_args
                    .iter()
                    .zip(act_args.iter())
                    .enumerate()
                    .all(
                        |(idx, (&e_raw, &a_raw))| match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                            (Some(e), Some(a)) => {
                                let is_const_param = self.generic_params.iter().any(|entry| {
                                    entry.owner_symbol == owner_sym
                                        && entry.param_index == idx as u32
                                        && entry.is_const
                                });
                                if is_const_param {
                                    self.const_arguments_compatible(e, a)
                                } else {
                                    self.types_compatible_for_conformance(e, a, depth + 1)
                                }
                            }
                            _ => false,
                        },
                    )
            }
            (TypeKind::Machine, TypeKind::Machine)
                if exp_row.data_second == act_row.data_second =>
            {
                let exp_params = self
                    .typed
                    .type_pool
                    .arguments_slice(exp_row.data_first, exp_row.data_second);
                let act_params = self
                    .typed
                    .type_pool
                    .arguments_slice(act_row.data_first, act_row.data_second);
                let params_ok =
                    exp_params
                        .iter()
                        .zip(act_params.iter())
                        .all(|(&exp_raw, &act_raw)| {
                            match (TypeId::new(exp_raw), TypeId::new(act_raw)) {
                                (Some(exp_p), Some(act_p)) => {
                                    self.types_compatible_for_conformance(exp_p, act_p, depth + 1)
                                }
                                _ => false,
                            }
                        });
                let ret_ok = match (
                    TypeId::new(exp_row.data_third),
                    TypeId::new(act_row.data_third),
                ) {
                    (Some(exp_ret), Some(act_ret)) => {
                        self.types_compatible_for_conformance(exp_ret, act_ret, depth + 1)
                    }
                    _ => false,
                };
                params_ok && ret_ok
            }
            _ => false,
        }
    }

    fn is_shared_u8_slice(&self, ty: TypeId) -> bool {
        let Some(ref_row) = self.typed.type_pool.row(ty) else {
            return false;
        };
        if ref_row.kind != TypeKind::Reference || ref_row.data_second != 0 {
            return false;
        }
        let Some(inner_id) = TypeId::new(ref_row.data_first) else {
            return false;
        };
        let Some(slice_row) = self.typed.type_pool.row(inner_id) else {
            return false;
        };
        slice_row.kind == TypeKind::Slice && TypeId::new(slice_row.data_first) == Some(TypeId::U8)
    }

    fn lookup_trait_method_by_symbol(
        &self,
        trait_sym: u32,
        method_name: &str,
    ) -> Option<&TraitMethodEntry> {
        let schema = self.find_trait_schema(trait_sym)?;
        schema
            .methods
            .iter()
            .find(|method| method.name == method_name)
    }

    // A qualified operation field must belong to the receiver's actual ancestry.
    // Two paths to the same declaration and application describe a single field.
    fn operation_field(&mut self, owner: u32, name: &str, origin: Option<&str>) -> Option<TypeId> {
        let schema = self.find_trait_schema(owner)?;
        if origin.is_none_or(|origin| origin == schema.name)
            && let Some(method) = schema.methods.iter().find(|method| method.name == name)
        {
            return Some(method.signature_type);
        }
        let mut pending = schema.parent_applications.clone();
        let mut seen = Vec::new();
        let mut selected = None;
        while let Some(application) = pending.pop() {
            if seen.contains(&application) {
                continue;
            }
            if seen.len() >= self.trait_schemas.len() {
                return None;
            }
            seen.push(application);
            let row = self.typed.type_pool.row(application)?;
            let &parent_index = self.trait_schema_by_symbol.get(row.data_first)?;
            let parent = &self.trait_schemas[parent_index];
            let arguments = match row.kind {
                TypeKind::Data => &[][..],
                TypeKind::GenericInstance => self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third),
                _ => return None,
            };
            if arguments.len() != parent.type_param_count as usize {
                return None;
            }
            let bindings =
                generic_bindings_for_owner(&self.generic_params, parent.symbol_id, arguments);
            if origin.is_none_or(|origin| origin == parent.name)
                && let Some(method) = parent.methods.iter().find(|method| method.name == name)
            {
                if selected.is_some() {
                    return None;
                }
                selected = Some(substitute_type(
                    &mut self.typed.type_pool,
                    method.signature_type,
                    &bindings,
                ));
            }
            for &ancestor in &parent.parent_applications {
                pending.push(substitute_type(
                    &mut self.typed.type_pool,
                    ancestor,
                    &bindings,
                ));
            }
        }
        selected
    }

    /// Build and Product captures can each supply an authenticated copy of
    /// layout.omg. Select in the caller's dependency scope even if no type
    /// annotation keeps an explicit import live.
    fn installed_data(
        &self,
        kind: IntrinsicDeclaration,
        caller: Option<SourceId>,
    ) -> Option<SymbolId> {
        let build = caller.map(|source| self.resolved.build_sources.contains(&source));
        let mut matching = self
            .resolved
            .intrinsics
            .iter()
            .filter_map(|&(symbol, found)| {
                (found == kind
                    && build.is_none_or(|scope| {
                        self.data_sources.get(symbol.raw()).is_some_and(|source| {
                            self.resolved.build_sources.contains(source) == scope
                        })
                    }))
                .then_some(symbol)
            });
        let symbol = matching.next()?;
        matching.next().is_none().then_some(symbol)
    }

    fn atomic_element_type(&self, carrier: TypeId) -> Option<TypeId> {
        let row = self.typed.type_pool.row(carrier)?;
        if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
            return None;
        }
        let name = self.data_names.get(row.data_first).copied()?;
        if name == "Atomic" && row.kind == TypeKind::GenericInstance && row.data_third >= 1 {
            let args = self
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third);
            return TypeId::new(args[0]);
        }
        match name {
            "AtomicBool" => Some(TypeId::BOOL),
            "AtomicU8" => Some(TypeId::U8),
            "AtomicU16" => Some(TypeId::U16),
            "AtomicU32" => Some(TypeId::U32),
            "AtomicU64" => Some(TypeId::U64),
            "AtomicI8" => Some(TypeId::I8),
            "AtomicI16" => Some(TypeId::I16),
            "AtomicI32" => Some(TypeId::I32),
            "AtomicI64" => Some(TypeId::I64),
            _ => None,
        }
    }

    fn method_owner(&self, selected: SymbolId) -> SymbolId {
        self.resolved
            .trait_method(selected)
            .map(|(owner, _)| owner)
            .or_else(|| self.resolved.conformance_member_owner(selected))
            .unwrap_or(selected)
    }

    fn conformance_method_entry(&self, owner: SymbolId, name: &str) -> Option<&ConformanceMethod> {
        let mut members = self
            .conformance_member_types
            .iter()
            .filter(|method| method.conformance_symbol == owner.raw() && method.name == name);
        let member = members.next()?;
        members.next().is_none().then_some(member)
    }

    fn member_signature(&self, selected: SymbolId, name: &str) -> Option<TypeId> {
        let owner = self.method_owner(selected);
        if let Some((_, ordinal)) = self.resolved.trait_method(selected) {
            return self
                .find_trait_schema(owner.raw())?
                .methods
                .get(ordinal as usize)
                .map(|method| method.signature_type);
        }
        self.conformance_method_entry(owner, name)
            .map(|method| method.signature)
            .or_else(|| {
                self.lookup_trait_method_by_symbol(owner.raw(), name)
                    .map(|method| method.signature_type)
            })
    }

    fn check_operational_refinements(
        &mut self,
        alias: SymbolId,
        required: SymbolId,
        fallback: SourceSpan,
    ) {
        let Some(schema) = self.find_trait_schema(required.raw()) else {
            return;
        };
        let Item::Trait(bound) = self.ast.items.item(schema.declaration) else {
            return;
        };
        if bound.refinement_clauses.is_empty() {
            return;
        }
        let methods = self
            .conformance_member_types
            .iter()
            .filter(|method| method.conformance_symbol == alias.raw());
        for clause in &bound.refinement_clauses {
            if let Some(name) = &clause.requirement
                && !methods
                    .clone()
                    .any(|method| method.name == name.as_str(self.ast))
            {
                self.record_refusal(TypeRefusalKind::ContractMismatch, fallback, None, None);
                return;
            }
        }
        let base = bound
            .refines
            .and_then(|base| self.resolved.type_symbol(self.dense_index, base));
        // Check the same supplied methods as before, including inherited
        // defaults. Rank failures by declaration order even if the alias
        // implements the operations in another order.
        let failure = methods
            .filter_map(|method| {
                let (axis, limit) = bound.refinement_clauses.iter().find_map(|clause| {
                    if clause
                        .requirement
                        .as_ref()
                        .is_some_and(|name| name.as_str(self.ast) != method.name)
                    {
                        return None;
                    }
                    let limit = &clause.signature;
                    method.effects.violation(limit).map(|axis| (axis, limit))
                })?;
                let operation = base
                    .and_then(|base| self.lookup_trait_method_by_symbol(base.raw(), &method.name));
                Some((operation, &method.name, axis, limit))
            })
            .min_by_key(|(operation, ..)| operation.map_or(u32::MAX, |op| op.id.signature_index));
        let Some((operation, name, axis, limit)) = failure else {
            return;
        };
        let span = operation
            .map(|op| {
                self.ast
                    .items
                    .state_signature(op.signature_handle)
                    .name
                    .source_span()
            })
            .unwrap_or(fallback);
        let message = match axis {
            RefinedAxis::Blocking if limit.block_modality == OperationalModality::Never => {
                format!(
                    "call may block but its caller's blocks ceiling is false in machine `{name}` (blocking)"
                )
            }
            RefinedAxis::Suspension if limit.suspend_modality == OperationalModality::Never => {
                format!(
                    "call may suspend but its caller's suspends ceiling is false in machine `{name}` (suspension)"
                )
            }
            RefinedAxis::Blocking => {
                format!("machine `{name}` does not guarantee blocking")
            }
            RefinedAxis::Suspension => {
                format!("machine `{name}` does not guarantee suspension")
            }
        };
        self.record_diagnostic(TypeRefusalKind::ContractMismatch, span, None, None, message);
    }

    fn trait_inherits_or_equals(&self, concrete: SymbolId, required: SymbolId) -> bool {
        if concrete == required {
            return true;
        }
        let mut pending = vec![concrete];
        let mut cursor = 0;
        while let Some(&current) = pending.get(cursor) {
            cursor += 1;
            if let Some(schema) = self.find_trait_schema(current.raw()) {
                for &parent in &schema.parent_traits {
                    if parent == required {
                        return true;
                    }
                    if !pending.contains(&parent) {
                        pending.push(parent);
                    }
                }
            }
        }
        false
    }

    fn resolved_trait_method(&self, reference: TypeReferenceHandle) -> Option<&TraitMethodEntry> {
        let member = self.resolved.type_symbol(self.dense_index, reference)?;
        let (owner, ordinal) = self.resolved.trait_method(member)?;
        self.find_trait_schema(owner.raw())?
            .methods
            .get(ordinal as usize)
    }

    fn push_generic_parameters(
        &mut self,
        owner_symbol: u32,
        type_parameters: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    ) -> usize {
        let saved_depth = self.active_generic_params.len();
        let params = self.ast.items.type_parameters(type_parameters);
        // Pass 1: register non-const type parameters first so const generic parameters declared
        // earlier in the same list (e.g. `<const Measure: CompactFieldMeasure<Payload>, Payload>`)
        // resolve `Payload` to this owner's type parameter rather than an unrelated outer symbol.
        for (index, parameter) in params.iter().enumerate() {
            if matches!(
                parameter.kind,
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
            ) {
                continue;
            }
            let param_index = index as u32;
            let param_name = parameter.name.as_str(self.ast).to_owned();
            if !self.generic_params.iter().any(|existing| {
                existing.owner_symbol == owner_symbol && existing.param_index == param_index
            }) {
                self.generic_params.push(GenericParamEntry {
                    owner_symbol,
                    param_index,
                    param_name: param_name.clone(),
                    param_symbol: self.resolved.parameter_symbol(parameter.name.source_span()),
                    is_const: false,
                    is_value_param: false,
                    is_existential: matches!(parameter.kind, TypeParameterKind::Implementation),
                    const_type: None,
                });
            }
            self.active_generic_params.push(ActiveGenericParam {
                param_symbol: self.resolved.parameter_symbol(parameter.name.source_span()),
                owner_symbol,
                param_index,
                param_name,
                is_const: false,
                const_type: None,
            });
        }
        // Pass 2: lower const/value parameter types now that all sibling type parameters are active.
        for (index, parameter) in params.iter().enumerate() {
            let (TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference }) = parameter.kind
            else {
                continue;
            };
            let param_index = index as u32;
            let param_name = parameter.name.as_str(self.ast).to_owned();
            let const_type = if type_reference.is_valid() {
                self.lower_type_reference(type_reference, parameter.name.source_span())
            } else {
                Some(TypeId::U64)
            };
            if let Some(existing) = self.generic_params.iter_mut().find(|existing| {
                existing.owner_symbol == owner_symbol && existing.param_index == param_index
            }) {
                if existing.const_type.is_none() && const_type.is_some() {
                    existing.const_type = const_type;
                }
            } else {
                self.generic_params.push(GenericParamEntry {
                    owner_symbol,
                    param_index,
                    param_name: param_name.clone(),
                    param_symbol: self.resolved.parameter_symbol(parameter.name.source_span()),
                    is_const: true,
                    is_value_param: matches!(parameter.kind, TypeParameterKind::Value { .. }),
                    is_existential: false,
                    const_type,
                });
            }
            self.active_generic_params.push(ActiveGenericParam {
                param_symbol: self.resolved.parameter_symbol(parameter.name.source_span()),
                owner_symbol,
                param_index,
                param_name,
                is_const: true,
                const_type,
            });
        }
        saved_depth
    }

    fn push_existing_owner_generic_params(&mut self, owner_symbol: u32) -> usize {
        let saved_depth = self.active_generic_params.len();
        let existing: Vec<ActiveGenericParam> = self
            .generic_params
            .iter()
            .filter(|entry| entry.owner_symbol == owner_symbol)
            .map(|entry| ActiveGenericParam {
                param_symbol: entry.param_symbol,
                owner_symbol: entry.owner_symbol,
                param_index: entry.param_index,
                param_name: entry.param_name.clone(),
                is_const: entry.is_const,
                const_type: entry.const_type,
            })
            .collect();
        self.active_generic_params.extend(existing);
        saved_depth
    }

    fn type_build_facet_method_call(
        &mut self,
        owner_symbol: u32,
        method_name: &str,
        type_argument_count: usize,
        argument_handles: &[ExpressionHandle],
        handle: ExpressionHandle,
    ) -> Option<TypeId> {
        use language_core::build_operations::{BuildFacet as Facet, BuildFacetMethod as Method};
        use symbol_resolved_trees::side_table::IntrinsicDeclaration::BuildFacet;
        let BuildFacet(facet) = self.resolved.intrinsic(owner_symbol)? else {
            return None;
        };
        let method = facet.method(method_name)?;
        let installed = |expected| {
            self.installed_data(BuildFacet(expected), None)
                .map(SymbolId::raw)
        };
        let result = match method {
            Method::Group => {
                if !argument_handles.is_empty() || !matches!(type_argument_count, 1 | 2) {
                    return None;
                }
                let settings = self
                    .typed
                    .type_pool
                    .intern_data(installed(Facet::TestGroupSettings)?);
                self.typed
                    .type_pool
                    .intern_reference(settings, REFERENCE_ACCESS_MUTABLE)
            }
            Method::Entry => self
                .typed
                .type_pool
                .intern_data(installed(Facet::ProductEntryRef)?),
            Method::Schema => self
                .typed
                .type_pool
                .intern_data(installed(Facet::ProductTypeSchema)?),
            Method::Provider => self
                .typed
                .type_pool
                .intern_data(installed(Facet::ProductProviderRef)?),
            Method::RequiredOutputPath
            | Method::ProductTypeSchemaPath
            | Method::ProductProviderRefPath => {
                if !argument_handles.is_empty() {
                    return None;
                }
                let bytes = self.typed.type_pool.intern_slice(TypeId::U8);
                self.typed
                    .type_pool
                    .intern_reference(bytes, REFERENCE_ACCESS_SHARED)
            }
            Method::Engine
            | Method::Tag
            | Method::Stdin
            | Method::Stdout
            | Method::Stderr
            | Method::File
            | Method::Directory
            | Method::PrivateFilesystem
            | Method::WriteLine
            | Method::Enable
            | Method::EmitReport => TypeId::UNIT,
        };
        for &argument in argument_handles {
            self.type_expression(argument, None)?;
        }
        self.typed
            .record_build_method(self.dense_index.expression_slot(handle)?, method);
        Some(result)
    }

    /// Check the installed stub's unit placeholder and its own record type.
    /// The Product path itself has no value or type in this source graph.
    fn product_description_result(
        &self,
        target: SymbolId,
        expected: ReflectionDeclaration,
    ) -> Option<TypeId> {
        let &machine_index = self.top_level_machine_by_symbol.get(target.raw())?;
        let (source_id, _, _, signature) = &self.top_level_machines[machine_index];
        let pool = &self.typed.type_pool;
        let signature = pool.row(*signature)?;
        if signature.kind != TypeKind::Machine
            || signature.data_second != 1
            || pool.arguments_slice(signature.data_first, signature.data_second)
                != [TypeId::UNIT.raw()]
        {
            return None;
        }
        let result = TypeId::new(signature.data_third)?;
        let record = pool.row(result)?;
        let owner = record.data_first;
        let entry = CoreVocabularyCatalog::declaration(CoreVocabulary::Reflection(expected))?;
        (matches!(record.kind, TypeKind::Data | TypeKind::GenericInstance)
            && self.data_sources.get(owner) == Some(source_id)
            && self.owner_lifetime_counts.get(owner) == Some(&1)
            && self.data_names.get(owner) == Some(&entry.declaration))
        .then_some(result)
    }

    fn lookup_data_symbol_by_name(&self, data_name: &str) -> Option<u32> {
        self.unique_data_symbol(data_name, None)
    }

    fn unique_data_symbol(&self, name: &str, source: Option<SourceId>) -> Option<u32> {
        match source {
            Some(src) => self
                .data_symbols_by_source_name
                .get(src.0 as u32, name)
                .copied()
                .flatten(),
            None => self.data_symbols_by_name.get(0, name).copied().flatten(),
        }
    }

    fn lookup_data_symbol_by_name_in(&self, data_name: &str, source_id: SourceId) -> Option<u32> {
        let path = self.resolved.product_path(source_id, data_name)?;
        if let Some(target) = path.source {
            return self.unique_data_symbol(path.declaration, Some(target));
        }
        self.unique_data_symbol(path.declaration, Some(source_id))
            .or_else(|| self.lookup_data_symbol_by_name(path.declaration))
    }

    fn lookup_top_level_machine_with_symbol(
        &self,
        machine_name: &str,
        source_id: SourceId,
    ) -> Option<(Option<SymbolId>, TypeId)> {
        let index = self
            .top_level_machine_by_source_name
            .get(source_id.0 as u32, machine_name)
            .or_else(|| self.top_level_machine_by_name.get(0, machine_name))
            .copied()?;
        let (_, _, sym, sig) = self.top_level_machines[index];
        Some((sym, sig))
    }

    #[inline]
    fn lookup_variant_by_owner_and_name(
        &self,
        owner_symbol: u32,
        variant_name: &str,
    ) -> Option<&DataVariantEntry<'input>> {
        let &index = self.data_variant_by_name.get(owner_symbol, variant_name)?;
        self.data_variants.get(index)
    }

    #[inline]
    fn resolved_variant(&self, handle: ExpressionHandle) -> Option<&DataVariantEntry<'input>> {
        let symbol = self.resolved.expression_symbol(self.dense_index, handle)?;
        let (owner, ordinal) = self.resolved.variant_owner(symbol)?;
        let &index = self.data_variant_by_ordinal.get((owner.raw(), ordinal))?;
        self.data_variants.get(index)
    }

    fn register_declaration_types(&mut self, needed: Option<&[ItemHandle]>) {
        // First pass: register nominal data, trait, capability, domain, alias, and const
        // symbols (plus lifetime counts and compile-time integer const values) so forward
        // references and const array extents resolve in any declaration order.
        for &item_handle in needed.unwrap_or(&self.ast.roots.items) {
            let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
            match self.ast.items.item(item_handle) {
                Item::Data(data) => {
                    if let Some(symbol) = symbol {
                        let data_type = self.typed.type_pool.intern_data(symbol.raw());
                        self.bind_symbol_type(symbol, data_type);
                        if let Some(item_slot) = self.dense_index.item_slot(item_handle) {
                            let _ = self.typed.bind_item_type(item_slot, data_type);
                        }
                        self.record_data_name(
                            symbol.raw(),
                            data.name.as_str(self.ast),
                            Some(data.name.source_span().source_id),
                        );
                        if self.ast.items.proof_facts(data.requires_facts).iter().any(|fact| {
                            matches!(fact, ProofFact::Expression(expression)
                                if matches!(self.ast.expressions.expression(*expression), ExpressionNode::Boolean(false)))
                        }) {
                            self.empty_data.push(data_type);
                        }
                        self.owner_lifetime_counts
                            .insert(symbol.raw(), data.lifetime_parameters.len() as u32);
                        let saved_generics =
                            self.push_generic_parameters(symbol.raw(), data.type_parameters);
                        self.active_generic_params.truncate(saved_generics);
                    }
                }
                Item::TypeAlias(alias) => {
                    if let Some(symbol) = symbol {
                        self.record_alias(TypeAliasEntry {
                            symbol_id: symbol.raw(),
                            expansion_reference: alias.expansion,
                        });
                        self.owner_lifetime_counts
                            .insert(symbol.raw(), alias.lifetime_parameters.len() as u32);
                        let saved_generics =
                            self.push_generic_parameters(symbol.raw(), alias.type_parameters);
                        self.active_generic_params.truncate(saved_generics);
                    }
                }
                Item::Trait(trait_def) => {
                    if let Some(symbol) = symbol {
                        let nominal_type = self.typed.type_pool.intern_data(symbol.raw());
                        self.bind_symbol_type(symbol, nominal_type);
                        if let Some(item_slot) = self.dense_index.item_slot(item_handle) {
                            let _ = self.typed.bind_item_type(item_slot, nominal_type);
                        }
                        self.owner_lifetime_counts
                            .insert(symbol.raw(), trait_def.lifetime_parameters.len() as u32);
                    }
                }
                Item::Conformance(_) => {
                    if let Some(symbol) = symbol {
                        self.conformance_owners.push(symbol.raw());
                    }
                }
                Item::Capability(_) | Item::Domain(_) => {
                    if let Some(symbol) = symbol {
                        let nominal_type = self.typed.type_pool.intern_data(symbol.raw());
                        self.bind_symbol_type(symbol, nominal_type);
                        if let Some(item_slot) = self.dense_index.item_slot(item_handle) {
                            let _ = self.typed.bind_item_type(item_slot, nominal_type);
                        }
                    }
                }
                Item::Machine(machine) => {
                    if let Some(symbol) = symbol {
                        self.owner_lifetime_counts
                            .insert(symbol.raw(), machine.lifetime_parameters.len() as u32);
                    }
                }
                Item::Const(constant) if needed.is_none() => {
                    if let Some(symbol) = symbol {
                        self.const_symbols[symbol.zero_based_index()] = true;
                        if !constant.type_reference.is_valid() {
                            self.inferred_constants.push((symbol, item_handle, false));
                        }
                        self.const_values_by_symbol[symbol.zero_based_index()] =
                            self.eval_const_u64(constant.value(), 0);
                    }
                }
                _ => {}
            }
        }
    }

    fn type_declarations(&mut self) {
        self.register_declaration_types(None);
        // Fixed-point passes over constants so multi-hop derived constants
        // (`const A = 16; const B = A * 2; const C = (B as u64) * 3;`) fold across files.
        for _ in 0..8 {
            let mut made_progress = false;
            for &item_handle in &self.ast.roots.items {
                if let Item::Const(constant) = self.ast.items.item(item_handle)
                    && let Some(symbol) = self.resolved.item_symbol(self.dense_index, item_handle)
                    && self.const_value_for_symbol(symbol).is_none()
                    && let Some(value) = self.eval_const_u64(constant.value(), 0)
                {
                    self.const_values_by_symbol[symbol.zero_based_index()] = Some(value);
                    made_progress = true;
                }
            }
            if !made_progress {
                break;
            }
        }

        // Pass 1.5: lower all type aliases first so cross-file generic aliases
        // (e.g. `CLayout<Record>`, `Chosen<u64>`, `CompactFieldMeasure<Payload>`) have their
        // generic parameters and expanded types registered before any machine/data uses them.
        for &item_handle in &self.ast.roots.items {
            match self.ast.items.item(item_handle) {
                Item::TypeAlias(alias) => {
                    let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
                    let item_slot = self.dense_index.item_slot(item_handle);
                    self.type_alias_declaration(alias, symbol, item_slot);
                }
                Item::Conformance(conformance) if conformance.alias.is_some() => {
                    // Pre-register named conformance descriptor types (e.g. `InitSlot` in
                    // `Build::bind(builder, InitSlot, plugin_init)`) before machine bodies type.
                    if let Some(conf_symbol) =
                        self.resolved.item_symbol(self.dense_index, item_handle)
                        && self.symbol_type(conf_symbol).is_none()
                    {
                        let descriptor_ty = self.typed.type_pool.intern_data(conf_symbol.raw());
                        self.bind_symbol_type(conf_symbol, descriptor_ty);
                    }
                }
                _ => {}
            }
        }

        // Refresh any const generic parameter types registered during Pass 1 that referenced
        // a generic `Item::TypeAlias` before Pass 1.5 lowered its expansion (e.g. `TaskWorker<A, R>`).
        let pending_alias_expansions: Vec<(usize, u32, Vec<u32>)> = self
            .generic_params
            .iter()
            .enumerate()
            .filter_map(|(idx, entry)| {
                let const_ty = entry.const_type?;
                let row = self.typed.type_pool.row(const_ty)?;
                if row.kind == TypeKind::GenericInstance
                    && self.find_alias(row.data_first).is_some()
                {
                    let args = self
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)
                        .to_vec();
                    Some((idx, row.data_first, args))
                } else {
                    None
                }
            })
            .collect();
        for (idx, alias_sym, args) in pending_alias_expansions {
            if let Some(expanded) =
                self.resolve_applied_alias_type(alias_sym, &args, SourceSpan::default())
            {
                self.generic_params[idx].const_type = Some(expanded);
            }
        }

        // Second pass: lower full signatures for data fields/variants, traits,
        // capabilities, domains, propositions, measures, constants, and machines.
        for &item_handle in &self.ast.roots.items {
            let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
            let item_slot = self.dense_index.item_slot(item_handle);
            match self.ast.items.item(item_handle) {
                Item::TypeAlias(_) => {}
                Item::Data(data) => self.type_data_declaration(data, symbol),
                Item::Const(constant) => self.type_const_declaration(constant, symbol, item_slot),
                Item::Trait(trait_def) => {
                    self.type_trait_declaration(item_handle, trait_def, symbol)
                }
                Item::Capability(capability) => self.type_capability_declaration(capability),
                Item::Domain(domain) => self.type_domain_declaration(domain, symbol),
                Item::Proposition(proposition) => {
                    self.type_proposition_declaration(proposition, symbol)
                }
                Item::Measure(measure) => self.type_measure_declaration(measure, symbol, item_slot),
                _ => {}
            }
        }
        // An applied callback names a trait member even when the trait follows the machine.
        for &item_handle in &self.ast.roots.items {
            if let Item::Machine(machine) = self.ast.items.item(item_handle) {
                let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
                self.type_machine_declaration(
                    machine,
                    symbol,
                    self.dense_index.item_slot(item_handle),
                );
            }
        }
        // Third pass: check conformances after all traits, data, and machines are registered
        // so forward-declared traits (e.g. `IssuedBy satisfies AccessPolicy` before `trait AccessPolicy`)
        // resolve against their own file's trait schema.
        for &item_handle in &self.ast.roots.items {
            if let Item::Conformance(conformance) = self.ast.items.item(item_handle) {
                let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
                self.type_conformance_declaration(conformance, symbol);
            }
        }
        self.check_boundary_retained_custody();
    }

    fn type_alias_declaration(
        &mut self,
        alias: &'input TypeAliasDefinition,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        let Some(alias_symbol) = symbol else {
            return;
        };
        let saved_lifetimes = self.push_lifetimes(&alias.lifetime_parameters);
        let saved_generics = self.push_existing_owner_generic_params(alias_symbol.raw());
        if let Some(expanded_type) =
            self.resolve_alias_type(alias_symbol.raw(), alias.name.source_span())
        {
            self.bind_symbol_type(alias_symbol, expanded_type);
            if let Some(slot) = item_slot {
                let _ = self.typed.bind_item_type(slot, expanded_type);
            }
        }
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
    }

    fn resolve_alias_type(&mut self, symbol_id: u32, span: SourceSpan) -> Option<TypeId> {
        if let Some(sym) = SymbolId::new(symbol_id)
            && let Some(cached) = self.symbol_type(sym)
        {
            return Some(cached);
        }
        self.lower_alias_expansion_uncached(symbol_id, span)
    }

    fn lower_alias_expansion_uncached(
        &mut self,
        symbol_id: u32,
        span: SourceSpan,
    ) -> Option<TypeId> {
        if self.active_alias_stack.contains(&symbol_id) {
            self.record_refusal(TypeRefusalKind::AliasCycle, span, None, None);
            return None;
        }
        let expansion_reference = self.find_alias(symbol_id)?;
        let saved_generics = self.push_existing_owner_generic_params(symbol_id);
        self.active_alias_stack.push(symbol_id);
        let lowered = self.lower_type_reference(expansion_reference, span);
        self.active_alias_stack.pop();
        self.active_generic_params.truncate(saved_generics);
        lowered
    }

    fn resolve_applied_alias_type(
        &mut self,
        owner_symbol_id: u32,
        lowered_args: &[u32],
        span: SourceSpan,
    ) -> Option<TypeId> {
        let const_bindings: Vec<(SymbolId, u64)> = self
            .generic_params
            .iter()
            .filter(|entry| entry.owner_symbol == owner_symbol_id && entry.is_const)
            .filter_map(|entry| {
                let arg_raw = *lowered_args.get(entry.param_index as usize)?;
                let arg_ty = TypeId::new(arg_raw)?;
                let value = self.typed.type_pool.const_u64_value(arg_ty)?;
                Some((entry.param_symbol?, value))
            })
            .collect();
        if !const_bindings.is_empty() {
            let saved_const_params =
                std::mem::replace(&mut self.active_const_param_values, const_bindings);
            let expanded = self.lower_alias_expansion_uncached(owner_symbol_id, span);
            self.active_const_param_values = saved_const_params;
            let bindings =
                generic_bindings_for_owner(&self.generic_params, owner_symbol_id, lowered_args);
            return expanded.map(|ty| substitute_type(&mut self.typed.type_pool, ty, &bindings));
        }
        let expanded = self.resolve_alias_type(owner_symbol_id, span)?;
        let bindings =
            generic_bindings_for_owner(&self.generic_params, owner_symbol_id, lowered_args);
        let has_symbolic_const_arg = self
            .generic_params
            .iter()
            .filter(|entry| entry.owner_symbol == owner_symbol_id && entry.is_const)
            .any(|entry| {
                lowered_args
                    .get(entry.param_index as usize)
                    .and_then(|&raw| TypeId::new(raw))
                    .is_some_and(|arg_ty| self.typed.type_pool.const_u64_value(arg_ty).is_none())
            });
        if has_symbolic_const_arg
            && self
                .typed
                .type_pool
                .row(expanded)
                .is_some_and(|row| row.kind == TypeKind::Array)
            && matches!(
                self.typed.type_pool.array_extent(expanded),
                FixedArrayExtent::Expression { .. }
            )
        {
            return Some(
                self.typed
                    .type_pool
                    .intern_generic_instance(owner_symbol_id, lowered_args),
            );
        }
        Some(substitute_type(
            &mut self.typed.type_pool,
            expanded,
            &bindings,
        ))
    }

    fn expand_alias_instances_in_type(
        &mut self,
        type_id: TypeId,
        span: SourceSpan,
        depth: usize,
    ) -> TypeId {
        if depth >= 16 {
            return type_id;
        }
        let Some(row) = self.typed.type_pool.row(type_id) else {
            return type_id;
        };
        match row.kind {
            TypeKind::GenericInstance => {
                let owner = row.data_first;
                if let Some(signed) = self.is_generic_width_integer(type_id)
                    && let [argument] = self
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)
                    && let Some(width) = TypeId::new(*argument)
                        .and_then(|argument| self.typed.type_pool.const_u64_value(argument))
                {
                    if width == 0 {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            None,
                            Some(type_id),
                            "an integer width must be positive (TypeMismatch)".into(),
                        );
                    } else if let Ok(width) = u32::try_from(width) {
                        return self.typed.type_pool.intern(TypeKind::Int, signed, width, 0);
                    } else {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            None,
                            Some(type_id),
                            "the integer width exceeds the type table's capacity (TypeMismatch)"
                                .into(),
                        );
                    }
                    return type_id;
                }
                let raw_args: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                let mut changed = false;
                let mut expanded_args = Vec::with_capacity(raw_args.len());
                for raw in raw_args {
                    if let Some(arg_ty) = TypeId::new(raw) {
                        let next = self.expand_alias_instances_in_type(arg_ty, span, depth + 1);
                        if next != arg_ty {
                            changed = true;
                        }
                        expanded_args.push(next.raw());
                    } else {
                        expanded_args.push(raw);
                    }
                }
                if self.find_alias(owner).is_some() {
                    return self
                        .resolve_applied_alias_type(owner, &expanded_args, span)
                        .unwrap_or(type_id);
                }
                if changed {
                    self.typed
                        .type_pool
                        .intern_generic_instance(owner, &expanded_args)
                } else {
                    type_id
                }
            }
            TypeKind::Reference => {
                let Some(referent) = TypeId::new(row.data_first) else {
                    return type_id;
                };
                let next = self.expand_alias_instances_in_type(referent, span, depth + 1);
                if next == referent {
                    type_id
                } else {
                    self.typed.type_pool.intern_reference(next, row.data_second)
                }
            }
            TypeKind::Slice => {
                let Some(element) = TypeId::new(row.data_first) else {
                    return type_id;
                };
                let next = self.expand_alias_instances_in_type(element, span, depth + 1);
                if next == element {
                    type_id
                } else {
                    self.typed.type_pool.intern_slice(next)
                }
            }
            TypeKind::Tuple => {
                let raw_elements: Vec<u32> = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_first, row.data_second)
                    .to_vec();
                let mut changed = false;
                let mut next_elements = Vec::with_capacity(raw_elements.len());
                for raw in raw_elements {
                    let elem = TypeId::new(raw).unwrap_or(TypeId::UNIT);
                    let next = self.expand_alias_instances_in_type(elem, span, depth + 1);
                    if next != elem {
                        changed = true;
                    }
                    next_elements.push(next);
                }
                if changed {
                    self.typed.type_pool.intern_tuple(&next_elements)
                } else {
                    type_id
                }
            }
            _ => type_id,
        }
    }

    fn substitute_and_expand_aliases(
        &mut self,
        type_id: TypeId,
        bindings: &[(u32, TypeId)],
        span: SourceSpan,
    ) -> TypeId {
        let substituted = substitute_type(&mut self.typed.type_pool, type_id, bindings);
        self.expand_alias_instances_in_type(substituted, span, 0)
    }

    fn type_data_declaration(&mut self, data: &'input DataDefinition, symbol: Option<SymbolId>) {
        let Some(owner_symbol) = symbol else {
            return;
        };
        let saved_lifetimes = self.push_lifetimes(&data.lifetime_parameters);
        let saved_generics = self.push_generic_parameters(owner_symbol.raw(), data.type_parameters);
        if let Some(quotient) = &data.quotient {
            let _ = self.lower_type_reference(quotient.carrier, data.name.source_span());
        }
        let mut field_index: u32 = 0;
        for member in self.ast.items.data_members(data.members) {
            match member {
                DataMember::Field(field) => {
                    if let Some(field_type) =
                        self.lower_type_reference(field.type_reference, field.name.source_span())
                    {
                        let field_name = field.name.as_str(self.ast);
                        // Existential type-witness field (`State: |proof|::Type<0>`): bring
                        // `State` into scope as a dependent type parameter for sibling fields
                        // (`at: Sampler<State>; state: State;`).
                        if self.typed.type_pool.row(field_type).is_some_and(|row| {
                            row.kind == TypeKind::GenericInstance
                                && self.resolved.intrinsic(row.data_first)
                                    == Some(IntrinsicDeclaration::TypeWitness)
                        }) {
                            let witness_index = 1000 + field_index;
                            self.generic_params.push(GenericParamEntry {
                                owner_symbol: owner_symbol.raw(),
                                param_index: witness_index,
                                param_symbol: None,
                                param_name: field_name.to_owned(),
                                is_const: false,
                                is_value_param: false,
                                is_existential: false,
                                const_type: None,
                            });
                            self.active_generic_params.push(ActiveGenericParam {
                                param_symbol: None,
                                owner_symbol: owner_symbol.raw(),
                                param_index: witness_index,
                                param_name: field_name.to_owned(),
                                is_const: false,
                                const_type: None,
                            });
                        }
                        self.record_data_field(DataFieldEntry {
                            owner_symbol: owner_symbol.raw(),
                            field_index,
                            field_name,
                            field_type,
                        });
                    }
                    field_index = field_index.saturating_add(1);
                }
                DataMember::Variant(variant) => {
                    let variant_name = variant.name.as_str(self.ast);
                    let mut payload_fields = Vec::new();
                    for (payload_index, payload_field) in self
                        .ast
                        .items
                        .data_payload_fields(variant.payload)
                        .iter()
                        .enumerate()
                    {
                        let field_type = self
                            .lower_type_reference(
                                payload_field.type_reference,
                                payload_field.name.source_span(),
                            )
                            .unwrap_or(TypeId::UNIT);
                        payload_fields.push(VariantPayloadField {
                            field_index: payload_index as u32,
                            field_name: payload_field.name.as_str(self.ast),
                            field_type,
                        });
                    }
                    let variant_index = self.data_variants.len();
                    let ordinal = self
                        .data_variant_counts
                        .get(owner_symbol.raw())
                        .copied()
                        .unwrap_or(0);
                    self.data_variant_counts
                        .insert(owner_symbol.raw(), ordinal + 1);
                    if !self
                        .data_variant_by_name
                        .contains_key(owner_symbol.raw(), variant_name)
                    {
                        self.data_variant_by_name.insert(
                            owner_symbol.raw(),
                            variant_name,
                            variant_index,
                        );
                    }
                    self.data_variant_by_ordinal
                        .insert((owner_symbol.raw(), ordinal), variant_index);
                    self.data_variants.push(DataVariantEntry {
                        owner_symbol: owner_symbol.raw(),
                        variant_name,
                        fields: payload_fields,
                    });
                }
                DataMember::Retired(_) => {}
            }
        }
        for fact in self.ast.items.proof_facts(data.requires_facts) {
            if let ProofFact::Expression(expr) = fact {
                self.collect_case_type_equations_from_expression(owner_symbol.raw(), *expr, 0);
            }
        }
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
    }

    fn type_trait_declaration(
        &mut self,
        declaration: ItemHandle,
        trait_def: &'input TraitDefinition,
        symbol: Option<SymbolId>,
    ) {
        let owner_sym = symbol.map_or(0, SymbolId::raw);
        let saved_lifetimes = self.push_lifetimes(&trait_def.lifetime_parameters);
        let saved_generics = self.push_generic_parameters(owner_sym, trait_def.type_parameters);
        let mut parent_traits = Vec::new();
        let mut parent_applications = Vec::new();
        for &parent in self
            .ast
            .type_references
            .type_reference_handles(trait_def.parents)
        {
            if let Some(owner) = self.resolved.type_symbol(self.dense_index, parent) {
                parent_traits.push(owner);
            }
            if let Some(application) =
                self.lower_type_reference(parent, trait_def.name.source_span())
            {
                parent_applications.push(application);
            }
        }
        let mut refined_application = None;
        if let Some(refined) = trait_def.refines {
            if let Some(owner) = self.resolved.type_symbol(self.dense_index, refined) {
                parent_traits.push(owner);
            }
            refined_application = self.lower_type_reference(refined, trait_def.name.source_span());
        }
        for field in self.ast.items.trait_fields(trait_def.fields) {
            let _ = self.lower_type_reference(field.type_reference, field.name.source_span());
        }
        let mut methods = Vec::new();
        for &sig_handle in self.ast.items.state_signatures(trait_def.machines) {
            let sig = self.ast.items.state_signature(sig_handle);
            let (sig_type, method_generic_owner) =
                self.lower_state_signature_type_with_owner(sig, sig.name.source_span());
            let parameter_domains = self
                .ast
                .items
                .state_parameters(sig.parameters)
                .iter()
                .map(|&param_handle| {
                    let param = self.ast.items.state_parameter(param_handle);
                    self.binding_domain(param.type_reference)
                })
                .collect();
            methods.push(TraitMethodEntry {
                id: typed_trees::side_table::TraitMethodId {
                    trait_symbol: owner_sym,
                    signature_index: u32::try_from(methods.len()).expect("signature index"),
                },
                name: sig.name.as_str(self.ast).to_owned(),
                signature_handle: sig_handle,
                signature_type: sig_type,
                method_generic_owner,
                parameter_domains,
                has_default: sig.default_body.is_some(),
                effects: MethodEffects {
                    blocks: sig.block_modality,
                    suspends: sig.suspend_modality,
                },
            });
        }
        let mut const_param_trait_requirements = Vec::new();
        for (index, param) in self
            .ast
            .items
            .type_parameters(trait_def.type_parameters)
            .iter()
            .enumerate()
        {
            if let TypeParameterKind::Const { type_reference } = param.kind
                && type_reference.is_valid()
                && let Some(owner) = self.resolved.type_symbol(self.dense_index, type_reference)
            {
                const_param_trait_requirements.push((index as u32, owner));
            }
        }
        let schema_index = self.trait_schemas.len();
        self.trait_schema_by_symbol.insert(owner_sym, schema_index);
        self.trait_schemas.push(TraitSchemaEntry {
            symbol_id: owner_sym,
            name: trait_def.name.as_str(self.ast).to_owned(),
            type_param_count: self
                .ast
                .items
                .type_parameters(trait_def.type_parameters)
                .len() as u32,
            lifetime_param_count: trait_def.lifetime_parameters.len() as u32,
            declaration,
            is_refinement: trait_def.refines.is_some() || !trait_def.refinement_clauses.is_empty(),
            parent_traits,
            parent_applications,
            refined_application,
            const_param_trait_requirements,
            methods,
        });
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
    }

    fn type_capability_declaration(&mut self, capability: &CapabilityDefinition) {
        for member in self.ast.items.capability_members(capability.members) {
            match member {
                CapabilityMember::Field(field) => {
                    let _ =
                        self.lower_type_reference(field.type_reference, field.name.source_span());
                }
                CapabilityMember::State(state) => {
                    let _ = self.lower_state_signature_type(
                        &state.signature,
                        state.signature.name.source_span(),
                    );
                }
            }
        }
    }

    fn type_domain_declaration(&mut self, domain: &DomainDefinition, symbol: Option<SymbolId>) {
        let owner_sym = symbol.map_or(0, SymbolId::raw);
        let saved_generics = self.push_generic_parameters(owner_sym, domain.type_parameters);
        if domain.target_type.is_valid()
            && let Some(carrier_ty) =
                self.lower_type_reference(domain.target_type, domain.name.source_span())
            && owner_sym != 0
            && !self.is_generic_parameter_type(carrier_ty)
        {
            self.domain_carrier_types.insert(owner_sym, carrier_ty);
        }
        for &arg in self
            .ast
            .type_references
            .type_reference_handles(domain.index_arguments)
        {
            let _ = self.lower_type_reference(arg, domain.name.source_span());
        }
        if let Some(domain_sym) = symbol {
            for fact in self.ast.items.proof_facts(domain.facts) {
                if let ProofFact::Expression(expr) = fact {
                    self.collect_case_type_equations_from_expression(domain_sym.raw(), *expr, 0);
                }
            }
        }
        self.active_generic_params.truncate(saved_generics);
    }

    fn type_proposition_declaration(
        &mut self,
        proposition: &PropositionDefinition,
        symbol: Option<SymbolId>,
    ) {
        let owner_sym = symbol.map_or(0, SymbolId::raw);
        let saved_generics = self.push_generic_parameters(owner_sym, proposition.type_parameters);
        for &param_handle in self.ast.items.state_parameters(proposition.parameters) {
            let param = self.ast.items.state_parameter(param_handle);
            if param.type_reference.is_valid() {
                let _ = self.lower_type_reference(param.type_reference, param.name.source_span());
            }
        }
        self.active_generic_params.truncate(saved_generics);
    }

    fn type_measure_declaration(
        &mut self,
        measure: &MeasureDefinition,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        let mut param_types = Vec::new();
        if measure.parameter.is_valid() {
            let param = self.ast.items.state_parameter(measure.parameter);
            let param_ty = self
                .lower_type_reference(param.type_reference, param.name.source_span())
                .unwrap_or(TypeId::UNIT);
            param_types.push(param_ty);
        }
        let return_ty = self
            .lower_type_reference(measure.return_type, SourceSpan::default())
            .unwrap_or(TypeId::UNIT);
        let measure_ty = self.typed.type_pool.intern_machine(&param_types, return_ty);
        if let Some(measure_sym) = symbol {
            self.bind_symbol_type(measure_sym, measure_ty);
        }
        if let Some(slot) = item_slot {
            let _ = self.typed.bind_item_type(slot, measure_ty);
        }
    }

    fn check_termination_promise(
        &mut self,
        requirement: syntax_trees::item::StateSignatureHandle,
        machine: &Machine,
    ) {
        if self
            .ast
            .items
            .state_signature(requirement)
            .terminates_guarantee
            && !machine.terminates_guarantee
        {
            self.record_diagnostic(
                TypeRefusalKind::ContractMismatch,
                machine.name.source_span(),
                None,
                None,
                "termination promise invokes a callable without a termination guarantee".to_owned(),
            );
        }
    }

    fn type_conformance_declaration(
        &mut self,
        conformance: &'input ConformanceItem,
        symbol: Option<SymbolId>,
    ) {
        let conf_sym = symbol.map_or(0, SymbolId::raw);
        let saved_lifetimes = self.push_lifetimes(&conformance.lifetime_parameters);
        let saved_generics = self.push_generic_parameters(conf_sym, conformance.type_parameters);
        for lt in &conformance.trait_lifetime_arguments {
            if !self.is_lifetime_in_scope(lt.as_str(self.ast)) {
                self.record_refusal(
                    TypeRefusalKind::InvalidLifetimeArgument,
                    lt.source_span(),
                    None,
                    None,
                );
            }
        }
        let mut target_owner_symbol: Option<u32> = None;
        let mut lowered_trait_args: Vec<TypeId> = Vec::new();
        for &arg in self
            .ast
            .type_references
            .type_reference_handles(conformance.trait_arguments)
        {
            if let Some(arg_ty) =
                self.lower_type_reference(arg, conformance.trait_name.source_span())
            {
                lowered_trait_args.push(arg_ty);
                if target_owner_symbol.is_none() {
                    let carrier = self.typed.type_pool.peel_references(arg_ty);
                    if let Some(row) = self.typed.type_pool.row(carrier)
                        && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    {
                        target_owner_symbol = Some(row.data_first);
                    }
                }
            }
        }

        let selected_trait = symbol.and_then(|symbol| self.resolved.conformance_trait(symbol));
        let trait_schema =
            selected_trait.and_then(|selected| self.find_trait_schema(selected.raw()).cloned());
        let alias_name = conformance
            .alias
            .as_ref()
            .map(|alias| alias.as_str(self.ast).to_owned());

        let alias_symbol = alias_name.as_ref().and(symbol);
        let trait_symbol = selected_trait.map_or(0, SymbolId::raw);

        // Unnamed implementations share the trait and arguments as their key.
        // A named implementation belongs to its declaration, even if a second
        // file independently declares the same alias for the same trait.
        if self.conformance_keys.iter().any(|existing| {
            existing.trait_symbol == trait_symbol
                && existing.alias_symbol == alias_symbol
                && existing.argument_types == lowered_trait_args
        }) {
            self.record_refusal(
                TypeRefusalKind::ContractMismatch,
                conformance.trait_name.source_span(),
                None,
                None,
            );
        } else {
            self.conformance_keys.push(ConformanceKeyEntry {
                lifetimes: self.callback_lifetimes(
                    conformance.lifetime_parameters.len(),
                    self.ast
                        .type_references
                        .type_reference_handles(conformance.trait_arguments),
                ),
                trait_symbol,
                alias_symbol,
                argument_types: lowered_trait_args.clone(),
            });
        }
        let trait_arg_handles = self
            .ast
            .type_references
            .type_reference_handles(conformance.trait_arguments);
        let trait_bindings = if let Some(schema) = &trait_schema {
            if lowered_trait_args.len() as u32 != schema.type_param_count {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    conformance.trait_name.source_span(),
                    None,
                    None,
                );
            }
            for &(param_index, required) in &schema.const_param_trait_requirements {
                let Some(&reference) = trait_arg_handles.get(param_index as usize) else {
                    continue;
                };
                let Some(supplied) = self.resolved.type_symbol(self.dense_index, reference) else {
                    continue;
                };
                let Some(implemented) = self.resolved.conformance_trait(supplied) else {
                    continue;
                };
                let satisfies = self.trait_inherits_or_equals(implemented, required)
                    || self
                        .find_trait_schema(required.raw())
                        .is_some_and(|candidate| {
                            candidate.is_refinement
                                && candidate.parent_traits.iter().any(|&parent| {
                                    self.trait_inherits_or_equals(implemented, parent)
                                })
                        });
                if !satisfies {
                    let supplied_name = match self.ast.type_references.type_reference(reference) {
                        TypeReferenceNode::Named(ident) => ident.as_str(self.ast),
                        TypeReferenceNode::Generic { base_name, .. } => base_name.as_str(self.ast),
                        _ => "",
                    };
                    let supplied_leaf = supplied_name.rsplit("::").next().unwrap_or(supplied_name);
                    let implemented_name = self
                        .find_trait_schema(implemented.raw())
                        .map_or("", |schema| schema.name.as_str());
                    let required_name = self
                        .find_trait_schema(required.raw())
                        .map_or("", |schema| schema.name.as_str());
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        conformance.trait_name.source_span(),
                        None,
                        None,
                        format!(
                            "`{supplied_leaf}` implements `{implemented_name}<>`, which neither is nor inherits `{required_name}`"
                        ),
                    );
                } else {
                    self.check_operational_refinements(
                        supplied,
                        required,
                        conformance.trait_name.source_span(),
                    );
                }
            }
            if !conformance.trait_lifetime_arguments.is_empty()
                && conformance.trait_lifetime_arguments.len() as u32 != schema.lifetime_param_count
            {
                self.record_refusal(
                    TypeRefusalKind::InvalidLifetimeArgument,
                    conformance.trait_name.source_span(),
                    None,
                    None,
                );
            }
            let raw_args: Vec<u32> = lowered_trait_args.iter().map(|ty| ty.raw()).collect();
            generic_bindings_for_owner(&self.generic_params, schema.symbol_id, &raw_args)
        } else {
            Vec::new()
        };

        let mut provided_methods: Vec<String> = Vec::new();
        for (ordinal, member) in self
            .ast
            .items
            .conformance_members(conformance.members)
            .iter()
            .enumerate()
        {
            match member {
                ConformanceMember::Machine(machine)
                | ConformanceMember::TraitDefault { machine, .. }
                | ConformanceMember::Synthesized(machine) => {
                    let member = self.resolved.conformance_member_symbol(conf_sym, ordinal);
                    let member_owner = member.map_or(conf_sym, SymbolId::raw);
                    let sig_ty = self.lower_machine_signature(machine, member_owner);
                    if let Some(member) = member {
                        if let Some(method) = self.lookup_trait_method_by_symbol(
                            trait_symbol,
                            machine.name.as_str(self.ast),
                        ) {
                            self.typed.bind_projected_method(member.raw(), method.id);
                        }
                        self.bind_symbol_type(member, sig_ty);
                    }
                    let method_name = machine.name.as_str(self.ast).to_owned();
                    provided_methods.push(method_name.clone());
                    if alias_symbol.is_some() {
                        self.conformance_member_types.push(ConformanceMethod {
                            conformance_symbol: conf_sym,
                            inherited: None,
                            name: method_name.clone(),
                            signature: sig_ty,
                            effects: MethodEffects {
                                blocks: machine.block_modality,
                                suspends: machine.suspend_modality,
                            },
                        });
                    }

                    if let Some(schema) = &trait_schema
                        && let Some(expected_method) = schema
                            .methods
                            .iter()
                            .find(|declared| declared.name == method_name)
                    {
                        self.check_termination_promise(expected_method.signature_handle, machine);
                        let substituted_expected = substitute_type(
                            &mut self.typed.type_pool,
                            expected_method.signature_type,
                            &trait_bindings,
                        );
                        self.typed.metrics.callable_contract_checks = self
                            .typed
                            .metrics
                            .callable_contract_checks
                            .saturating_add(1);
                        let implementation_label = match alias_name.as_deref() {
                            Some(alias) => format!("{alias}::{method_name}"),
                            None => method_name.clone(),
                        };
                        if !self.signatures_compatible(substituted_expected, sig_ty) {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                machine.name.source_span(),
                                Some(substituted_expected),
                                Some(sig_ty),
                                "conformance member signature differs from its requirement"
                                    .to_owned(),
                            );
                        }
                        self.check_conformance_member_callback_binders(
                            expected_method.signature_handle,
                            machine,
                            &trait_bindings,
                            &implementation_label,
                            &method_name,
                            substituted_expected,
                            sig_ty,
                        );
                        if let Some(clause) = self.conformance_member_requires_violation(
                            expected_method.signature_handle,
                            machine,
                        ) {
                            self.record_diagnostic(
                                TypeRefusalKind::ContractMismatch,
                                machine.name.source_span(),
                                Some(substituted_expected),
                                Some(sig_ty),
                                format!(
                                    "cannot prove that requirement `{method_name}` implies `{clause}` required by implementation `{implementation_label}`"
                                ),
                            );
                        }
                        if !self.conformance_member_domains_compatible(
                            expected_method.signature_handle,
                            machine,
                            &trait_bindings,
                        ) {
                            self.record_refusal(
                                TypeRefusalKind::ContractMismatch,
                                machine.name.source_span(),
                                Some(substituted_expected),
                                Some(sig_ty),
                            );
                        }
                    }

                    let owner =
                        target_owner_symbol.or_else(|| self.first_parameter_data_owner(sig_ty));
                    if let Some(owner_symbol) = owner {
                        self.attached_methods.push(AttachedMethodEntry {
                            owner_symbol,
                            method_name,
                            method_symbol: None,
                            signature_type: sig_ty,
                            generic_owner_symbol: Some(conf_sym),
                        });
                    }
                }
                ConformanceMember::Selection { requirement, .. } => {
                    let name = requirement.as_str(self.ast);
                    if let Some(member) = self.resolved.conformance_member_symbol(conf_sym, ordinal)
                        && let Some(method) = self.lookup_trait_method_by_symbol(trait_symbol, name)
                    {
                        let method_id = method.id;
                        let original_signature = method.signature_type;
                        let signature_handle = method.signature_handle;
                        if let Some(target) = self.resolved.selected_machine(member)
                            && let Some(selected) =
                                self.ast.root_item_handles().iter().copied().find(|&item| {
                                    self.resolved.item_symbol(self.dense_index, item)
                                        == Some(target)
                                })
                            && let Item::Machine(machine) = self.ast.items.item(selected)
                        {
                            self.check_termination_promise(signature_handle, machine);
                        }
                        let signature = substitute_type(
                            &mut self.typed.type_pool,
                            original_signature,
                            &trait_bindings,
                        );
                        self.typed.bind_projected_method(member.raw(), method_id);
                        self.bind_symbol_type(member, signature);
                    } else {
                        self.record_refusal(
                            TypeRefusalKind::ContractMismatch,
                            requirement.source_span(),
                            None,
                            None,
                        );
                    }
                    provided_methods.push(name.to_owned());
                }
            }
        }

        // Verify all required (non-default) trait methods are supplied by this conformance,
        // and register inherited default trait methods under the conformance alias.
        if let Some(schema) = &trait_schema {
            for (signature_index, declared) in schema.methods.iter().enumerate() {
                if !provided_methods.iter().any(|name| name == &declared.name) {
                    if declared.has_default {
                        if alias_symbol.is_some() {
                            let substituted = substitute_type(
                                &mut self.typed.type_pool,
                                declared.signature_type,
                                &trait_bindings,
                            );
                            self.conformance_member_types.push(ConformanceMethod {
                                conformance_symbol: conf_sym,
                                inherited: Some(InheritedMethod {
                                    application: self.typed.type_pool.intern_generic_instance(
                                        schema.symbol_id,
                                        &lowered_trait_args
                                            .iter()
                                            .map(|ty| ty.raw())
                                            .collect::<Vec<_>>(),
                                    ),
                                    signature_index: signature_index as u32,
                                    member_index: (self
                                        .ast
                                        .items
                                        .conformance_members(conformance.members)
                                        .len()
                                        + signature_index)
                                        as u32,
                                    method_owner: declared.method_generic_owner,
                                }),
                                name: declared.name.clone(),
                                signature: substituted,
                                effects: declared.effects,
                            });
                        }
                    } else {
                        self.record_refusal(
                            TypeRefusalKind::ContractMismatch,
                            conformance.trait_name.source_span(),
                            Some(declared.signature_type),
                            None,
                        );
                    }
                }
            }
        }

        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
    }

    fn first_parameter_data_owner(&self, signature_type: TypeId) -> Option<u32> {
        let row = self.typed.type_pool.row(signature_type)?;
        if row.kind != TypeKind::Machine || row.data_second == 0 {
            return None;
        }
        let first_param_raw = *self
            .typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .first()?;
        let first_param = TypeId::new(first_param_raw)?;
        let carrier = self.typed.type_pool.peel_references(first_param);
        let carrier_row = self.typed.type_pool.row(carrier)?;
        matches!(carrier_row.kind, TypeKind::Data | TypeKind::GenericInstance)
            .then_some(carrier_row.data_first)
    }

    fn lower_machine_signature(&mut self, machine: &'input Machine, generic_owner: u32) -> TypeId {
        let saved_lifetimes = self.push_lifetimes(&machine.lifetime_parameters);
        let saved_generics = self.push_generic_parameters(generic_owner, machine.type_parameters);
        let state_handles = self.ast.items.state_handles(machine.states);
        let machine_type = if let Some(&entry_state_handle) = state_handles.first() {
            let entry_state = self.ast.items.state(entry_state_handle);
            let mut parameter_types = Vec::new();
            for &parameter_handle in self.ast.items.state_parameters(entry_state.parameters) {
                let parameter = self.ast.items.state_parameter(parameter_handle);
                let parameter_type = self
                    .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                    .unwrap_or(TypeId::UNIT);
                parameter_types.push(parameter_type);
            }
            let return_type = self
                .lower_type_reference(entry_state.return_type, machine.name.source_span())
                .unwrap_or(TypeId::UNIT);
            self.typed
                .type_pool
                .intern_machine(&parameter_types, return_type)
        } else {
            self.typed.type_pool.intern_machine(&[], TypeId::UNIT)
        };
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
        machine_type
    }

    fn type_constant_initializer(
        &mut self,
        constant: &ConstDefinition,
        expected: Option<TypeId>,
    ) -> Option<TypeId> {
        let initializer = constant.value();
        let first = self.refusal_messages.len();
        // The checked initializer returns the declared carrier even if no
        // product machine uses the constant.
        let result = self.type_at_destination(initializer, expected, Destination::Result);
        // A direct query always demands native metadata. Nested calls stay
        // subject to the evaluator's control flow and crash checks.
        if self
            .dense_index
            .expression_slot(initializer)
            .and_then(|slot| self.typed.call_target_for_expression(slot))
            .and_then(|symbol| self.resolved.intrinsic(symbol))
            == Some(IntrinsicDeclaration::CodeLayout)
        {
            self.record_diagnostic(
                TypeRefusalKind::ContractMismatch,
                self.ast.expressions.source_span(initializer),
                expected,
                result,
                LATE_CODE_LAYOUT_REASON.into(),
            );
        }
        for message in &mut self.refusal_messages[first..] {
            message.insert_str(
                0,
                &format!("constant `{}` evaluation: ", constant.name.as_str(self.ast)),
            );
        }
        result
    }

    fn type_const_declaration(
        &mut self,
        constant: &ConstDefinition,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        if !constant.type_reference.is_valid() {
            return;
        }
        let Some(const_type) =
            self.lower_type_reference(constant.type_reference, constant.name.source_span())
        else {
            return;
        };
        if let Some(const_symbol) = symbol {
            self.bind_symbol_type(const_symbol, const_type);
        }
        if let Some(slot) = item_slot {
            let _ = self.typed.bind_item_type(slot, const_type);
        }
    }

    // An omitted annotation leaves an invalid type handle, distinct from an
    // authored unit type. Resolve dependencies before typing any consumer.
    fn infer_constant(&mut self, index: usize) -> Option<TypeId> {
        let (symbol, handle, started) = self.inferred_constants[index];
        if let Some(carrier) = self.symbol_type(symbol) {
            return Some(carrier);
        }
        let Item::Const(constant) = self.ast.items.item(handle) else {
            unreachable!()
        };
        let span = constant.name.source_span();
        if started || self.constant_depth >= 64 {
            let message = if started {
                "constant bound callable depends on its own value"
            } else {
                "constant type dependency exceeds the nesting limit"
            };
            self.record_diagnostic(
                TypeRefusalKind::MissingAnnotation,
                span,
                None,
                None,
                message.into(),
            );
            return None;
        }
        self.inferred_constants[index].2 = true;
        self.constant_depth += 1;
        let carrier = self.type_constant_initializer(constant, None);
        self.constant_depth -= 1;
        let Some(carrier) = carrier.filter(|&carrier| {
            !matches!(
                self.typed.type_pool.kind(carrier),
                None | Some(TypeKind::UntypedFloat | TypeKind::UntypedInt | TypeKind::Never)
            )
        }) else {
            self.record_diagnostic(
                TypeRefusalKind::MissingAnnotation,
                span,
                None,
                None,
                "constant needs a type annotation because its initializer has no determined type"
                    .into(),
            );
            return None;
        };
        self.bind_symbol_type(symbol, carrier);
        if let Some(slot) = self.dense_index.item_slot(handle) {
            let _ = self.typed.bind_item_type(slot, carrier);
        }
        Some(carrier)
    }

    fn type_machine_declaration(
        &mut self,
        machine: &'input Machine,
        symbol: Option<SymbolId>,
        item_slot: Option<u32>,
    ) {
        let attached_owner = symbol
            .and_then(|machine_symbol| self.resolved.attached_owner(machine_symbol))
            .map(SymbolId::raw);
        let saved_owner_generics = attached_owner
            .map(|owner| self.push_existing_owner_generic_params(owner))
            .unwrap_or(self.active_generic_params.len());
        let generic_owner = symbol.map_or(0, SymbolId::raw);
        let machine_type = self.lower_machine_signature(machine, generic_owner);
        let saved_req_generics = self.push_existing_owner_generic_params(generic_owner);
        let saved_req_lifetimes = self.push_lifetimes(&machine.lifetime_parameters);
        for clause in self.ast.items.satisfies_clauses(machine.satisfies) {
            let Some(machine_symbol) = symbol else {
                continue;
            };
            let Some(&(_, required)) = self
                .resolved
                .satisfied_traits
                .iter()
                .find(|(span, _)| *span == clause.trait_name.source_span())
            else {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    clause.trait_name.source_span(),
                    None,
                    None,
                );
                continue;
            };
            let req_name = clause
                .requirement
                .as_ref()
                .map(|r| r.as_str(self.ast).to_owned())
                .unwrap_or_default();
            let trait_args: Option<Vec<TypeId>> = self
                .ast
                .type_references
                .type_reference_handles(clause.arguments)
                .iter()
                .map(|&arg| self.lower_type_reference(arg, clause.trait_name.source_span()))
                .collect();
            let Some(trait_args) = trait_args else {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    clause.trait_name.source_span(),
                    None,
                    None,
                );
                continue;
            };
            self.machine_satisfies.push((
                machine_symbol,
                required,
                req_name,
                trait_args,
                self.callback_lifetimes(
                    machine.lifetime_parameters.len(),
                    self.ast
                        .type_references
                        .type_reference_handles(clause.arguments),
                ),
            ));
        }
        for (index, param) in self
            .ast
            .items
            .type_parameters(machine.type_parameters)
            .iter()
            .enumerate()
        {
            if let TypeParameterKind::Const { type_reference } = param.kind
                && type_reference.is_valid()
            {
                match self.ast.type_references.type_reference(type_reference) {
                    TypeReferenceNode::Named(_) => {
                        if let Some(method) = self
                            .resolved_trait_method(type_reference)
                            .map(|member| member.id)
                        {
                            self.const_param_callable_requirements.push((
                                generic_owner,
                                index as u32,
                                method,
                                Vec::new(),
                            ));
                        }
                    }
                    TypeReferenceNode::StaticSelection(selection) => {
                        if let Some((_, arguments)) = self
                            .callback_applications
                            .iter()
                            .find(|(reference, _)| *reference == type_reference)
                            && let Some(owner) =
                                self.resolved.type_symbol(self.dense_index, type_reference)
                            && let Some(member) = selection.selected_members(self.ast).last()
                            && let Some(method) = self
                                .lookup_trait_method_by_symbol(owner.raw(), member.as_str(self.ast))
                                .map(|entry| entry.id)
                        {
                            self.const_param_callable_requirements.push((
                                generic_owner,
                                index as u32,
                                method,
                                arguments.clone(),
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
        self.active_lifetimes.truncate(saved_req_lifetimes);
        self.active_generic_params.truncate(saved_req_generics);
        self.active_generic_params.truncate(saved_owner_generics);

        if let Some(machine_symbol) = symbol {
            self.bind_symbol_type(machine_symbol, machine_type);
        }
        if let Some(slot) = item_slot {
            let _ = self.typed.bind_item_type(slot, machine_type);
        }
        if let Some(owner_symbol) = attached_owner {
            let Some(&entry) = self.ast.items.state_handles(machine.states).first() else {
                return;
            };
            let method_name = self.ast.items.state(entry).name.as_str(self.ast).to_owned();
            self.attached_methods.push(AttachedMethodEntry {
                owner_symbol,
                method_name,
                method_symbol: symbol,
                signature_type: machine_type,
                generic_owner_symbol: symbol.map(SymbolId::raw),
            });
        } else {
            let machine_source_id = machine.name.source_span().source_id;
            let machine_name = machine.name.as_str(self.ast);
            let machine_index = self.top_level_machines.len();
            self.top_level_machines
                .push((machine_source_id, machine_name, symbol, machine_type));
            self.top_level_machine_by_source_name.insert(
                machine_source_id.0 as u32,
                machine_name,
                machine_index,
            );
            self.top_level_machine_by_name
                .insert(0, machine_name, machine_index);
            if let Some(sym) = symbol {
                self.top_level_machine_by_symbol
                    .insert(sym.raw(), machine_index);
            }
        }

        // Recursively declare nested machines with enclosing lifetimes and generics in scope
        // so sibling/outer references resolve their signatures cleanly.
        let saved_nested_lifetimes = self.push_lifetimes(&machine.lifetime_parameters);
        let saved_nested_generics = self.push_existing_owner_generic_params(generic_owner);
        for nested_handle in machine.nested_machines.handles() {
            if let Item::Machine(nested_machine) = self.ast.items.item(nested_handle) {
                let nested_sym = self.resolved.item_symbol(self.dense_index, nested_handle);
                let nested_slot = self.dense_index.item_slot(nested_handle);
                self.type_machine_declaration(nested_machine, nested_sym, nested_slot);
            }
        }
        self.active_generic_params.truncate(saved_nested_generics);
        self.active_lifetimes.truncate(saved_nested_lifetimes);
    }

    fn lower_state_signature_type(
        &mut self,
        signature: &'input StateSignature,
        span: SourceSpan,
    ) -> TypeId {
        self.lower_state_signature_type_with_owner(signature, span)
            .0
    }

    fn signature_generic_owner(span: SourceSpan) -> u32 {
        span.source_id
            .0
            .wrapping_mul(1_000_003)
            .wrapping_add(span.span.start.wrapping_mul(31))
            .wrapping_add(span.span.end)
            .wrapping_add(0x4000_0000) as u32
    }

    fn lower_state_signature_type_with_owner(
        &mut self,
        signature: &'input StateSignature,
        span: SourceSpan,
    ) -> (TypeId, u32) {
        let saved_lifetimes = self.push_lifetimes(&signature.lifetime_parameters);
        // Use a deterministic synthetic owner key for signature-local generic parameters
        // so trait/callable method type parameters (e.g. `<const Count: u64>`, `<T>`)
        // stay in scope while lowering the signature's parameter and return types.
        let sig_owner = Self::signature_generic_owner(span);
        let saved_generics = self.push_generic_parameters(sig_owner, signature.type_parameters);
        let mut parameter_types = Vec::new();
        for &parameter_handle in self.ast.items.state_parameters(signature.parameters) {
            let parameter = self.ast.items.state_parameter(parameter_handle);
            let parameter_type = self
                .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                .unwrap_or(TypeId::UNIT);
            parameter_types.push(parameter_type);
        }
        let return_type = self
            .lower_type_reference(signature.return_type, span)
            .unwrap_or(TypeId::UNIT);
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
        (
            self.typed
                .type_pool
                .intern_machine(&parameter_types, return_type),
            sig_owner,
        )
    }

    fn is_unsigned_integer_type(&self, type_id: TypeId) -> bool {
        if matches!(type_id, TypeId::UNTYPED_INT | TypeId::ADDRESS) {
            return true;
        }
        self.typed
            .type_pool
            .row(type_id)
            .is_some_and(|row| row.kind == TypeKind::Int && row.data_first == 0)
    }

    fn expression_has_non_unsigned_const_param(
        &self,
        expr: ExpressionHandle,
        depth: usize,
    ) -> bool {
        if depth >= 16 || !expr.is_valid() {
            return false;
        }
        match self.ast.expressions.expression(expr) {
            ExpressionNode::Name { .. } => self
                .resolved
                .expression_symbol(self.dense_index, expr)
                .and_then(|symbol| self.const_parameter(symbol))
                .and_then(|parameter| parameter.const_type)
                .is_some_and(|ty| !self.is_unsigned_integer_type(ty)),
            ExpressionNode::Boolean(_) | ExpressionNode::Float(_) | ExpressionNode::String(_) => {
                true
            }
            ExpressionNode::Call(call) => {
                let target_name = call.target.as_str(self.ast);
                let target_src = call.target.source_span().source_id;
                self.top_level_machine_by_source_name
                    .get(target_src.0 as u32, target_name)
                    .map(|&index| self.top_level_machines[index].3)
                    .and_then(|machine_ty| {
                        let row = self.typed.type_pool.row(machine_ty)?;
                        (row.kind == TypeKind::Machine)
                            .then(|| TypeId::new(row.data_third))
                            .flatten()
                    })
                    .is_some_and(|ret_ty| !self.is_unsigned_integer_type(ret_ty))
            }
            ExpressionNode::Integer(literal) => literal
                .landing()
                .is_some_and(|landing| landing.landed_type.is_signed()),
            ExpressionNode::Unary(unary) => {
                self.expression_has_non_unsigned_const_param(unary.operand, depth + 1)
            }
            ExpressionNode::Binary(binary) => {
                self.expression_has_non_unsigned_const_param(binary.left, depth + 1)
                    || self.expression_has_non_unsigned_const_param(binary.right, depth + 1)
            }
            ExpressionNode::Block(block) => {
                block.tail.is_valid()
                    && self.expression_has_non_unsigned_const_param(block.tail, depth + 1)
            }
            _ => false,
        }
    }

    fn unwrap_array_const_elements(&self, expr: ExpressionHandle) -> Option<Vec<ExpressionHandle>> {
        if !expr.is_valid() {
            return None;
        }
        match self.ast.expressions.expression(expr) {
            ExpressionNode::ArrayLiteral(array) => {
                Some(self.ast.expressions.expression_handles(*array).to_vec())
            }
            ExpressionNode::Block(block) => {
                if self
                    .ast
                    .statements
                    .block_statements(block.statements)
                    .is_empty()
                {
                    self.unwrap_array_const_elements(block.tail)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn is_array_const_expression(&self, expr: ExpressionHandle) -> bool {
        self.unwrap_array_const_elements(expr).is_some()
    }

    fn eval_closed_const_i128(&self, expr: ExpressionHandle, depth: u8) -> Option<i128> {
        if depth > 16 || !expr.is_valid() {
            return None;
        }
        match self.ast.expressions.expression(expr) {
            ExpressionNode::Integer(literal) => literal.value_u64().map(i128::from),
            ExpressionNode::Binary(binary) => {
                let left = self.eval_closed_const_i128(binary.left, depth + 1)?;
                let right = self.eval_closed_const_i128(binary.right, depth + 1)?;
                match binary.operator {
                    BinaryOperator::Add => left.checked_add(right),
                    BinaryOperator::Subtract => left.checked_sub(right),
                    BinaryOperator::Multiply => left.checked_mul(right),
                    _ => None,
                }
            }
            ExpressionNode::Block(block)
                if self
                    .ast
                    .statements
                    .block_statements(block.statements)
                    .is_empty() =>
            {
                self.eval_closed_const_i128(block.tail, depth + 1)
            }
            _ => None,
        }
    }

    fn const_array_element_is_valid(
        &mut self,
        expr: ExpressionHandle,
        elem_ty: TypeId,
        depth: u8,
    ) -> bool {
        if depth > 16 || !expr.is_valid() {
            return false;
        }
        match self.ast.expressions.expression(expr).clone() {
            ExpressionNode::Integer(literal) => {
                let Some(elem_row) = self.typed.type_pool.row(elem_ty) else {
                    return false;
                };
                if elem_row.kind != TypeKind::Int {
                    return false;
                }
                let expected_signed = elem_row.data_first == 1;
                let expected_width = elem_row.data_second;
                if let Some(landing) = literal.landing() {
                    let landed_ty =
                        type_id_from_landed_integer(&mut self.typed.type_pool, landing.landed_type);
                    if landed_ty != elem_ty {
                        return false;
                    }
                }
                if let Some(val) = literal.value_u64() {
                    if expected_signed {
                        expected_width >= 64 || val < (1u64 << (expected_width - 1))
                    } else {
                        expected_width >= 64 || val < (1u64 << expected_width)
                    }
                } else {
                    false
                }
            }
            ExpressionNode::Name { .. } => true,
            ExpressionNode::Unary(unary) => {
                self.const_array_element_is_valid(unary.operand, elem_ty, depth + 1)
            }
            ExpressionNode::Binary(binary) => {
                if matches!(
                    binary.operator,
                    BinaryOperator::Divide | BinaryOperator::Modulo
                ) {
                    return false;
                }
                if !self.const_array_element_is_valid(binary.left, elem_ty, depth + 1)
                    || !self.const_array_element_is_valid(binary.right, elem_ty, depth + 1)
                {
                    return false;
                }
                if let Some(value) = self.eval_closed_const_i128(expr, 0)
                    && let Some(elem_row) = self.typed.type_pool.row(elem_ty)
                    && elem_row.kind == TypeKind::Int
                {
                    let signed = elem_row.data_first == 1;
                    let width = elem_row.data_second;
                    if signed {
                        let min = if width >= 128 {
                            i128::MIN
                        } else {
                            -(1i128 << (width - 1))
                        };
                        let max = if width >= 128 {
                            i128::MAX
                        } else {
                            (1i128 << (width - 1)) - 1
                        };
                        if value < min || value > max {
                            return false;
                        }
                    } else {
                        let max = if width >= 127 {
                            i128::MAX
                        } else {
                            (1i128 << width) - 1
                        };
                        if value < 0 || value > max {
                            return false;
                        }
                    }
                }
                true
            }
            ExpressionNode::Block(block) => {
                self.ast
                    .statements
                    .block_statements(block.statements)
                    .is_empty()
                    && self.const_array_element_is_valid(block.tail, elem_ty, depth + 1)
            }
            _ => false,
        }
    }

    fn validate_const_array_expression(
        &mut self,
        expr: ExpressionHandle,
        expected_type: Option<TypeId>,
        span: SourceSpan,
    ) -> Option<TypeId> {
        let elements = self.unwrap_array_const_elements(expr)?;
        let Some(expected) = expected_type else {
            self.record_refusal(TypeRefusalKind::ContractMismatch, span, None, None);
            return None;
        };
        let Some(exp_row) = self.typed.type_pool.row(expected) else {
            self.record_refusal(
                TypeRefusalKind::ContractMismatch,
                span,
                Some(expected),
                None,
            );
            return None;
        };
        if exp_row.kind != TypeKind::Array {
            self.record_refusal(
                TypeRefusalKind::ContractMismatch,
                span,
                Some(expected),
                None,
            );
            return None;
        }
        let Some(elem_ty) = TypeId::new(exp_row.data_first) else {
            self.record_refusal(
                TypeRefusalKind::ContractMismatch,
                span,
                Some(expected),
                None,
            );
            return None;
        };
        match self.typed.type_pool.array_extent(expected) {
            FixedArrayExtent::Literal(expected_len) if elements.len() as u64 == expected_len => {}
            _ => {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    Some(expected),
                    None,
                );
                return None;
            }
        }
        let refusals_before = self.typed.refusals().len();
        for elem in elements {
            if !self.const_array_element_is_valid(elem, elem_ty, 0) {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    Some(expected),
                    None,
                );
                return None;
            }
            let elem_actual = self.type_expression(elem, Some(elem_ty));
            if self.typed.refusals().len() > refusals_before
                || elem_actual.is_none_or(|actual| {
                    !self.types_compatible_with_generic_expected(elem_ty, actual, 0)
                })
            {
                self.record_refusal(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    Some(expected),
                    None,
                );
                return None;
            }
        }
        Some(expected)
    }

    fn validate_const_generic_argument(
        &mut self,
        arg_ref: TypeReferenceHandle,
        expected_type: Option<TypeId>,
        is_value_param: bool,
        span: SourceSpan,
    ) -> bool {
        match self.ast.type_references.type_reference(arg_ref) {
            TypeReferenceNode::ConstExpression(expression) => {
                let expr = *expression;
                if !expr.is_valid() {
                    return true;
                }
                if self.is_array_const_expression(expr) {
                    return self
                        .validate_const_array_expression(expr, expected_type, span)
                        .is_some();
                }
                match self.ast.expressions.expression(expr) {
                    ExpressionNode::Integer(literal) => {
                        if let Some(landing) = literal.landing() {
                            let actual = type_id_from_landed_integer(
                                &mut self.typed.type_pool,
                                landing.landed_type,
                            );
                            if let Some(expected) = expected_type
                                && expected != TypeId::UNTYPED_INT
                                && actual != expected
                            {
                                self.record_refusal(
                                    TypeRefusalKind::TypeMismatch,
                                    span,
                                    Some(expected),
                                    Some(actual),
                                );
                                return false;
                            }
                        }
                    }
                    ExpressionNode::Name { .. } => {
                        let resolved = self.resolved.expression_symbol(self.dense_index, expr);
                        if let Some(active) =
                            resolved.and_then(|symbol| self.const_parameter(symbol))
                        {
                            if let (Some(expected), Some(actual)) =
                                (expected_type, active.const_type)
                                && !self.types_compatible_with_generic_expected(expected, actual, 0)
                            {
                                self.record_refusal(
                                    TypeRefusalKind::TypeMismatch,
                                    span,
                                    Some(expected),
                                    Some(actual),
                                );
                                return false;
                            }
                        } else if !is_value_param
                            && !resolved
                                .is_some_and(|symbol| self.const_symbols[symbol.zero_based_index()])
                        {
                            self.record_refusal(
                                TypeRefusalKind::TypeMismatch,
                                span,
                                expected_type,
                                None,
                            );
                            return false;
                        }
                    }
                    ExpressionNode::Call(_) if self.eval_const_u64(expr, 0).is_none() => {
                        self.record_refusal(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            expected_type,
                            None,
                        );
                        return false;
                    }
                    _ => {}
                }
                true
            }
            TypeReferenceNode::Named(identifier) => {
                let resolved_sym = self.resolved.type_symbol(self.dense_index, arg_ref);
                if let Some(active) = resolved_sym.and_then(|symbol| self.const_parameter(symbol)) {
                    if let (Some(expected), Some(actual)) = (expected_type, active.const_type)
                        && !self.types_compatible_with_generic_expected(expected, actual, 0)
                    {
                        self.record_refusal(
                            TypeRefusalKind::TypeMismatch,
                            identifier.source_span(),
                            Some(expected),
                            Some(actual),
                        );
                        return false;
                    }
                    return true;
                }
                if resolved_sym.is_some_and(|symbol| self.const_symbols[symbol.zero_based_index()])
                {
                    if let (Some(expected), Some(sym)) = (expected_type, resolved_sym)
                        && let Some(actual) = self.typed.symbol_type(sym.raw().saturating_sub(1))
                        && actual != expected
                    {
                        self.record_refusal(
                            TypeRefusalKind::TypeMismatch,
                            identifier.source_span(),
                            Some(expected),
                            Some(actual),
                        );
                        return false;
                    }
                    return true;
                }
                if !is_value_param
                    && let Some(expected) = expected_type
                    && self.typed.type_pool.row(expected).is_some_and(|row| {
                        matches!(
                            row.kind,
                            TypeKind::Int | TypeKind::Bool | TypeKind::Float | TypeKind::Array
                        )
                    })
                {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        identifier.source_span(),
                        Some(expected),
                        None,
                    );
                    return false;
                }
                true
            }
            TypeReferenceNode::StaticSelection(selection) => {
                if selection.type_reference.is_valid() {
                    let inner = selection.type_reference;
                    return self.validate_const_generic_argument(
                        inner,
                        expected_type,
                        is_value_param,
                        span,
                    );
                }
                let resolved_sym = self.resolved.type_symbol(self.dense_index, arg_ref);
                if let Some(sym) = resolved_sym
                    && self.const_value_for_symbol(sym).is_some()
                {
                    if let Some(expected) = expected_type
                        && let Some(actual) = self.typed.symbol_type(sym.raw().saturating_sub(1))
                        && actual != expected
                    {
                        self.record_refusal(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            Some(expected),
                            Some(actual),
                        );
                        return false;
                    }
                    return true;
                }
                if !is_value_param
                    && let Some(expected) = expected_type
                    && self.typed.type_pool.row(expected).is_some_and(|row| {
                        matches!(
                            row.kind,
                            TypeKind::Int | TypeKind::Bool | TypeKind::Float | TypeKind::Array
                        )
                    })
                {
                    self.record_refusal(TypeRefusalKind::TypeMismatch, span, Some(expected), None);
                    return false;
                }
                true
            }
            _ => {
                if !is_value_param
                    && let Some(expected) = expected_type
                    && self.typed.type_pool.row(expected).is_some_and(|row| {
                        matches!(
                            row.kind,
                            TypeKind::Int | TypeKind::Bool | TypeKind::Float | TypeKind::Array
                        )
                    })
                {
                    self.record_refusal(TypeRefusalKind::TypeMismatch, span, Some(expected), None);
                    return false;
                }
                true
            }
        }
    }

    fn lower_type_reference(
        &mut self,
        handle: TypeReferenceHandle,
        fallback_span: SourceSpan,
    ) -> Option<TypeId> {
        self.lower_type_reference_for_application(handle, fallback_span, false)
    }

    fn lower_type_reference_for_application(
        &mut self,
        handle: TypeReferenceHandle,
        fallback_span: SourceSpan,
        alias_argument: bool,
    ) -> Option<TypeId> {
        if !handle.is_valid() {
            return Some(TypeId::UNIT);
        }
        if self.active_const_param_values.is_empty()
            && let Some(slot) = self.dense_index.type_reference_slot(handle)
            && let Some(cached) = self.typed.type_reference_type(slot)
        {
            return Some(cached);
        }

        let lowered = match self.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Unit => Some(TypeId::UNIT),
            TypeReferenceNode::Named(identifier) => {
                let spelling = identifier.as_str(self.ast);
                if let Some(builtin) = builtin_type_from_name(&mut self.typed.type_pool, spelling) {
                    Some(builtin)
                } else if let Some(method) = self.resolved_trait_method(handle) {
                    Some(method.signature_type)
                } else if let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle) {
                    if matches!(
                        spelling,
                        "AtomicBool"
                            | "AtomicU8"
                            | "AtomicU16"
                            | "AtomicU32"
                            | "AtomicU64"
                            | "AtomicI8"
                            | "AtomicI16"
                            | "AtomicI32"
                            | "AtomicI64"
                    ) && !self.data_names.contains_key(symbol.raw())
                    {
                        self.record_data_name(symbol.raw(), spelling, None);
                    }
                    if let Some(active_gp) = self
                        .active_generic_params
                        .iter()
                        .rev()
                        .find(|param| {
                            if param.is_const {
                                param.param_symbol == Some(symbol)
                            } else {
                                param.param_name == spelling
                            }
                        })
                        .cloned()
                    {
                        let mut canonical_sym = symbol;
                        for entry in &mut self.generic_params {
                            if entry.owner_symbol == active_gp.owner_symbol
                                && entry.param_index == active_gp.param_index
                            {
                                if let Some(existing) = entry.param_symbol {
                                    canonical_sym = existing;
                                } else {
                                    entry.param_symbol = Some(symbol);
                                }
                            }
                        }
                        // Alias expansion and type-argument positions must preserve the
                        // generic parameter for substitution; ordinary value parameters
                        // keep their runtime carrier.
                        let gp_type = if active_gp.is_const
                            && self.type_argument_depth == 0
                            && !alias_argument
                        {
                            active_gp.const_type.unwrap_or(TypeId::U64)
                        } else {
                            self.typed.type_pool.intern(
                                TypeKind::GenericParam,
                                canonical_sym.raw(),
                                active_gp.param_index,
                                0,
                            )
                        };
                        self.bind_symbol_type(symbol, active_gp.const_type.unwrap_or(gp_type));
                        // A const parameter reads as its carrier in expressions, but
                        // an implementation selection needs its binder until Stage 05
                        // substitutes the selected index. Other applications retain
                        // their ordinary carrier type for type checking.
                        if active_gp.is_const
                            && self
                                .type_argument_owner
                                .is_some_and(|owner| self.conformance_owners.contains(&owner))
                        {
                            Some(self.typed.type_pool.intern(
                                TypeKind::GenericParam,
                                canonical_sym.raw(),
                                active_gp.param_index,
                                0,
                            ))
                        } else {
                            Some(gp_type)
                        }
                    } else {
                        let is_data_or_alias = self.find_alias(symbol.raw()).is_some()
                            || self.data_names.contains_key(symbol.raw());
                        if is_data_or_alias
                            && self.type_argument_owner.is_some()
                            && self.generic_params.iter().any(|param| {
                                param.owner_symbol == symbol.raw() && !param.is_existential
                            })
                        {
                            self.record_refusal(
                                TypeRefusalKind::ArityMismatch,
                                identifier.source_span(),
                                None,
                                None,
                            );
                            None
                        } else if is_data_or_alias
                            && self.type_argument_owner.is_some()
                            && self
                                .owner_lifetime_counts
                                .get(symbol.raw())
                                .is_some_and(|&count| count > 0)
                        {
                            self.record_refusal(
                                TypeRefusalKind::InvalidLifetimeArgument,
                                identifier.source_span(),
                                None,
                                None,
                            );
                            None
                        } else if self.type_argument_owner.is_some()
                            && let Some(value) = self.const_value_for_symbol(symbol)
                        {
                            Some(self.typed.type_pool.intern_const_u64(value))
                        } else if self.type_argument_depth > 0
                            && self.const_symbols[symbol.zero_based_index()]
                        {
                            // Keep the declaration identity until preparation evaluates the index.
                            Some(self.typed.type_pool.intern_data(symbol.raw()))
                        } else if self.find_alias(symbol.raw()).is_some() {
                            self.resolve_alias_type(symbol.raw(), identifier.source_span())
                        } else if let Some(existing) = self.symbol_type(symbol) {
                            Some(existing)
                        } else {
                            Some(self.typed.type_pool.intern_data(symbol.raw()))
                        }
                    }
                } else {
                    self.record_refusal(
                        TypeRefusalKind::UndeclaredType,
                        identifier.source_span(),
                        None,
                        None,
                    );
                    None
                }
            }
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                if let Some(lt) = lifetime
                    && !self.is_lifetime_in_scope(lt.as_str(self.ast))
                {
                    self.record_refusal(
                        TypeRefusalKind::InvalidLifetimeArgument,
                        lt.source_span(),
                        None,
                        None,
                    );
                }
                let referent_type = self.lower_type_reference(*referee, fallback_span)?;
                let access_tag = match access {
                    ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                    ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                        REFERENCE_ACCESS_MUTABLE
                    }
                };
                Some(
                    self.typed
                        .type_pool
                        .intern_reference(referent_type, access_tag),
                )
            }
            TypeReferenceNode::Slice { element_type } => {
                let lowered_element = self.lower_type_reference(*element_type, fallback_span)?;
                Some(self.typed.type_pool.intern_slice(lowered_element))
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let lowered_element = self.lower_type_reference(*element_type, fallback_span)?;
                let extent = match length {
                    FixedArrayLength::Literal(count) => FixedArrayExtent::Literal(*count as u64),
                    FixedArrayLength::ConstParameter(ident)
                    | FixedArrayLength::ConstCall(ident) => {
                        // Stage 02 binds the extent on the array handle, independently of
                        // the element. A same-named binder need not own this occurrence.
                        let symbol = self.resolved.type_symbol(self.dense_index, handle)?;
                        if matches!(length, FixedArrayLength::ConstCall(_))
                            && let Some(ret_ty) = self
                                .symbol_type(symbol)
                                .and_then(|machine| {
                                    let signature = self.typed.type_pool.row(machine)?;
                                    (signature.kind == TypeKind::Machine)
                                        .then(|| TypeId::new(signature.data_third))
                                        .flatten()
                                })
                                .or_else(|| {
                                    let return_type =
                                        self.ast.roots.items.iter().find_map(|&item| {
                                            if self.resolved.item_symbol(self.dense_index, item)
                                                != Some(symbol)
                                            {
                                                return None;
                                            }
                                            let Item::Machine(machine) = self.ast.items.item(item)
                                            else {
                                                return None;
                                            };
                                            let &entry = self
                                                .ast
                                                .items
                                                .state_handles(machine.states)
                                                .first()?;
                                            Some(self.ast.items.state(entry).return_type)
                                        })?;
                                    self.lower_type_reference(return_type, ident.source_span())
                                })
                            && !self.is_unsigned_integer_type(ret_ty)
                        {
                            self.record_refusal(
                                TypeRefusalKind::InvalidArrayExtent,
                                ident.source_span(),
                                None,
                                Some(ret_ty),
                            );
                            return None;
                        }
                        if let Some(value) = self.const_value_for_symbol(symbol) {
                            FixedArrayExtent::Literal(value)
                        } else {
                            if let Some(ty) = self
                                .generic_params
                                .iter()
                                .find(|entry| entry.is_const && entry.param_symbol == Some(symbol))
                                .and_then(|entry| entry.const_type)
                                && !self.is_unsigned_integer_type(ty)
                            {
                                self.record_refusal(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    ident.source_span(),
                                    None,
                                    Some(ty),
                                );
                                return None;
                            }
                            FixedArrayExtent::ConstParameter {
                                symbol_slot: symbol.raw(),
                            }
                        }
                    }
                    FixedArrayLength::Expression(expression_ref) => {
                        if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                            && self.expression_has_non_unsigned_const_param(*expr, 0)
                        {
                            self.record_refusal(
                                TypeRefusalKind::InvalidArrayExtent,
                                fallback_span,
                                None,
                                None,
                            );
                            return None;
                        }
                        let folded = if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                        {
                            match self.fold_const_u64(*expr, 0) {
                                Ok(value) => value,
                                Err(span) => {
                                    self.record_diagnostic(
                                        TypeRefusalKind::InvalidArrayExtent,
                                        span,
                                        None,
                                        None,
                                        "computed array extent: exact arithmetic may overflow `u64`".into(),
                                    );
                                    return None;
                                }
                            }
                        } else {
                            None
                        };
                        if let Some(value) = folded {
                            FixedArrayExtent::Literal(value)
                        } else if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                            && self.expression_references_const_generic_param(*expr, 0)
                            && let Some(expression_slot) = self.dense_index.expression_slot(*expr)
                        {
                            FixedArrayExtent::Expression {
                                module_slot: 0,
                                expression_slot,
                            }
                        } else if let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(*expression_ref)
                        {
                            let expr_ty = self.type_expression(*expr, None);
                            if let Some(ty) = expr_ty
                                && !self.is_unsigned_integer_type(ty)
                                && ty != TypeId::UNTYPED_INT
                            {
                                self.record_refusal(
                                    TypeRefusalKind::InvalidArrayExtent,
                                    fallback_span,
                                    None,
                                    Some(ty),
                                );
                                return None;
                            }
                            if matches!(
                                self.ast.expressions.expression(*expr),
                                ExpressionNode::Call(_)
                            ) && let Some(expression_slot) =
                                self.dense_index.expression_slot(*expr)
                            {
                                FixedArrayExtent::Expression {
                                    module_slot: 0,
                                    expression_slot,
                                }
                            } else {
                                FixedArrayExtent::Missing
                            }
                        } else {
                            FixedArrayExtent::Missing
                        }
                    }
                };
                let interned = self.typed.type_pool.intern_array(lowered_element, extent);
                if interned.is_none() {
                    self.record_refusal(
                        TypeRefusalKind::InvalidArrayExtent,
                        fallback_span,
                        None,
                        None,
                    );
                }
                interned
            }
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } => {
                let base_spelling = base_name.as_str(self.ast);
                if !matches!(base_spelling, "u" | "i")
                    && builtin_type_from_name(&mut self.typed.type_pool, base_spelling).is_some()
                {
                    self.record_refusal(
                        TypeRefusalKind::ArityMismatch,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    return None;
                }
                let owner_symbol = self
                    .resolved
                    .type_symbol(self.dense_index, handle)
                    .map(SymbolId::raw);
                let Some(owner_symbol_id) = owner_symbol else {
                    self.record_refusal(
                        TypeRefusalKind::UndeclaredType,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    return None;
                };

                if let Some(name) = match self.resolved.intrinsic(owner_symbol_id) {
                    Some(IntrinsicDeclaration::Atomic) => Some("Atomic"),
                    Some(IntrinsicDeclaration::Unsigned) => Some("u"),
                    Some(IntrinsicDeclaration::Signed) => Some("i"),
                    Some(IntrinsicDeclaration::TypeWitness) => Some("Type"),
                    _ => None,
                } && !self.data_names.contains_key(owner_symbol_id)
                {
                    self.record_data_name(owner_symbol_id, name, None);
                }
                for lt in lifetime_arguments {
                    if !self.is_lifetime_in_scope(lt.as_str(self.ast)) {
                        self.record_refusal(
                            TypeRefusalKind::InvalidLifetimeArgument,
                            lt.source_span(),
                            None,
                            None,
                        );
                    }
                }
                if let Some(&expected_lt_count) = self.owner_lifetime_counts.get(owner_symbol_id)
                    && (self.type_argument_owner.is_some() || !lifetime_arguments.is_empty())
                    && lifetime_arguments.len() as u32 != expected_lt_count
                {
                    self.record_refusal(
                        TypeRefusalKind::InvalidLifetimeArgument,
                        base_name.source_span(),
                        None,
                        None,
                    );
                    return None;
                }
                let arg_handles: Vec<TypeReferenceHandle> = self
                    .ast
                    .type_references
                    .type_reference_handles(*arguments)
                    .to_vec();
                let mut owner_params: Vec<GenericParamEntry> = self
                    .generic_params
                    .iter()
                    .filter(|param| param.owner_symbol == owner_symbol_id && !param.is_existential)
                    .cloned()
                    .collect();
                owner_params.sort_by_key(|param| param.param_index);
                if !owner_params.is_empty() {
                    if arg_handles.len() != owner_params.len() {
                        self.record_refusal(
                            TypeRefusalKind::ArityMismatch,
                            base_name.source_span(),
                            None,
                            None,
                        );
                        return None;
                    }
                    for (param, &argument_ref) in owner_params.iter().zip(arg_handles.iter()) {
                        if !param.is_const {
                            if matches!(
                                self.ast.type_references.type_reference(argument_ref),
                                TypeReferenceNode::ConstExpression(_)
                            ) {
                                self.record_refusal(
                                    TypeRefusalKind::TypeMismatch,
                                    base_name.source_span(),
                                    None,
                                    None,
                                );
                                return None;
                            }
                        } else if !self.validate_const_generic_argument(
                            argument_ref,
                            param.const_type,
                            param.is_value_param,
                            base_name.source_span(),
                        ) {
                            return None;
                        }
                    }
                }
                let mut lowered_arguments = Vec::new();
                let applies_alias = self.find_alias(owner_symbol_id).is_some();
                self.type_argument_depth += 1;
                let enclosing = self.type_argument_owner.replace(owner_symbol_id);
                for (arg_index, argument_ref) in arg_handles.into_iter().enumerate() {
                    let expected_const_ty = self
                        .generic_params
                        .iter()
                        .find(|entry| {
                            entry.owner_symbol == owner_symbol_id
                                && entry.param_index == arg_index as u32
                                && entry.is_const
                        })
                        .and_then(|entry| entry.const_type);
                    let argument_type = if let Some(expected_ty) = expected_const_ty
                        && let TypeReferenceNode::ConstExpression(expr) =
                            self.ast.type_references.type_reference(argument_ref)
                        && self.is_array_const_expression(*expr)
                    {
                        expected_ty
                    } else {
                        let Some(ty) = self.lower_type_reference_for_application(
                            argument_ref,
                            base_name.source_span(),
                            applies_alias,
                        ) else {
                            self.type_argument_depth -= 1;
                            self.type_argument_owner = enclosing;
                            return None;
                        };
                        ty
                    };
                    // The value expression has the carrier type, but a forwarded
                    // const argument in a type application names its binder.
                    let argument_type =
                        if owner_params.get(arg_index).is_some_and(|parameter| {
                            parameter.is_const && !parameter.is_value_param
                        }) && matches!(
                            self.ast.type_references.type_reference(argument_ref),
                            TypeReferenceNode::Named(_)
                        ) && let Some(symbol) =
                            self.resolved.type_symbol(self.dense_index, argument_ref)
                            && let Some(binder) = self.const_parameter(symbol)
                        {
                            self.typed.type_pool.intern(
                                TypeKind::GenericParam,
                                symbol.raw(),
                                binder.param_index,
                                0,
                            )
                        } else {
                            argument_type
                        };
                    lowered_arguments.push(argument_type.raw());
                }
                self.type_argument_depth -= 1;
                self.type_argument_owner = enclosing;
                if matches!(base_spelling, "u" | "i") && lowered_arguments.len() == 1 {
                    // Preserve the width binder until substitution. Reading it as an
                    // ordinary value here would cache its u64 carrier as the width.
                    let application = self
                        .typed
                        .type_pool
                        .intern_generic_instance(owner_symbol_id, &lowered_arguments);
                    Some(self.expand_alias_instances_in_type(
                        application,
                        base_name.source_span(),
                        0,
                    ))
                } else if applies_alias {
                    self.resolve_applied_alias_type(
                        owner_symbol_id,
                        &lowered_arguments,
                        base_name.source_span(),
                    )
                } else if lowered_arguments.is_empty() {
                    Some(self.typed.type_pool.intern_data(owner_symbol_id))
                } else {
                    Some(
                        self.typed
                            .type_pool
                            .intern_generic_instance(owner_symbol_id, &lowered_arguments),
                    )
                }
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                for domain_constraint in self.ast.type_references.constraints(*constraints) {
                    for &arg in self
                        .ast
                        .type_references
                        .type_reference_handles(domain_constraint.arguments)
                    {
                        let _ = self.lower_type_reference(arg, fallback_span);
                    }
                }
                self.lower_type_reference(*base_type, fallback_span)
            }
            TypeReferenceNode::Callable { signature } => {
                let state_signature = self.ast.items.state_signature(*signature);
                Some(self.lower_state_signature_type(state_signature, fallback_span))
            }
            TypeReferenceNode::ConstExpression(expression) => {
                if self.is_array_const_expression(*expression) {
                    self.record_refusal(
                        TypeRefusalKind::ContractMismatch,
                        fallback_span,
                        None,
                        None,
                    );
                    return None;
                }
                let _ = self.type_expression(*expression, Some(TypeId::U64));
                if let Some(value) = self.eval_const_u64(*expression, 0) {
                    Some(self.typed.type_pool.intern_const_u64(value))
                } else if let Some(transfer) = self.integer_supplier_exit(*expression)
                    && let syntax_trees::statement::TransitionExit::Crash(cause) = transfer.exit
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        self.ast.expressions.source_span(*expression),
                        None,
                        None,
                        format!("the static argument crashes with {cause:?}"),
                    );
                    None
                } else {
                    Some(TypeId::U64)
                }
            }
            TypeReferenceNode::StaticSelection(argument)
            | TypeReferenceNode::ConstructorCarrier(argument) => {
                if argument.type_reference.is_valid() {
                    self.lower_type_reference(argument.type_reference, fallback_span)
                } else if let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle) {
                    if let Some(application) = &argument.application
                        && (!application.arguments.is_empty() || application.member.is_valid())
                    {
                        let mut lowered_args = Vec::new();
                        for arg in &application.arguments {
                            let Some(argument_type) =
                                self.lower_static_machine_argument(arg, fallback_span)
                            else {
                                self.record_refusal(
                                    TypeRefusalKind::UndeclaredType,
                                    fallback_span,
                                    None,
                                    None,
                                );
                                return None;
                            };
                            lowered_args.push(argument_type.raw());
                        }
                        if application.member.is_valid()
                            && let Some(schema) = self.find_trait_schema(symbol.raw())
                        {
                            let Some([name]) = self
                                .ast
                                .expressions
                                .static_member(application.member)
                                .filter(|member| member.application.is_none())
                                .map(|member| member.path.as_ref())
                            else {
                                self.record_refusal(
                                    TypeRefusalKind::NotCallable,
                                    fallback_span,
                                    None,
                                    None,
                                );
                                return None;
                            };
                            if lowered_args.len() != schema.type_param_count as usize {
                                self.record_refusal(
                                    TypeRefusalKind::ArityMismatch,
                                    name.source_span(),
                                    None,
                                    None,
                                );
                                return None;
                            }
                            let Some(signature) = self
                                .lookup_trait_method_by_symbol(symbol.raw(), name.as_str(self.ast))
                                .map(|method| method.signature_type)
                            else {
                                self.record_refusal(
                                    TypeRefusalKind::NotCallable,
                                    name.source_span(),
                                    None,
                                    None,
                                );
                                return None;
                            };
                            let bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                symbol.raw(),
                                &lowered_args,
                            );
                            // Nominal identity still includes indices that do not occur
                            // in the member signature. Reuse these exact substitutions.
                            let arguments = lowered_args
                                .iter()
                                .copied()
                                .map(TypeId::new)
                                .collect::<Option<Vec<_>>>()?;
                            self.callback_applications.push((handle, arguments));
                            Some(substitute_type(
                                &mut self.typed.type_pool,
                                signature,
                                &bindings,
                            ))
                        } else if self.find_alias(symbol.raw()).is_some() {
                            self.resolve_applied_alias_type(
                                symbol.raw(),
                                &lowered_args,
                                fallback_span,
                            )
                        } else {
                            Some(
                                self.typed
                                    .type_pool
                                    .intern_generic_instance(symbol.raw(), &lowered_args),
                            )
                        }
                    } else if self.find_alias(symbol.raw()).is_some() {
                        self.resolve_alias_type(symbol.raw(), fallback_span)
                    } else {
                        Some(
                            self.symbol_type(symbol)
                                .unwrap_or_else(|| self.typed.type_pool.intern_data(symbol.raw())),
                        )
                    }
                } else {
                    self.record_refusal(TypeRefusalKind::UndeclaredType, fallback_span, None, None);
                    None
                }
            }
            TypeReferenceNode::SomeOpening(_) => {
                if let Some(symbol) = self.resolved.type_symbol(self.dense_index, handle) {
                    Some(
                        self.symbol_type(symbol)
                            .unwrap_or_else(|| self.typed.type_pool.intern_data(symbol.raw())),
                    )
                } else {
                    self.record_refusal(TypeRefusalKind::UndeclaredType, fallback_span, None, None);
                    None
                }
            }
        };

        if let Some(type_id) = lowered {
            if self.active_const_param_values.is_empty()
                && let Some(slot) = self.dense_index.type_reference_slot(handle)
            {
                let _ = self.typed.bind_type_reference_type(slot, type_id);
            }
            self.typed.metrics.lowered_type_refs =
                self.typed.metrics.lowered_type_refs.saturating_add(1);
        }
        lowered
    }

    fn type_bodies(&mut self) {
        self.inferred_constants
            .sort_unstable_by_key(|entry| entry.0.raw());
        for index in 0..self.inferred_constants.len() {
            if !self.inferred_constants[index].2 {
                self.infer_constant(index);
            }
        }
        for &item_handle in &self.ast.roots.items {
            let symbol = self.resolved.item_symbol(self.dense_index, item_handle);
            match self.ast.items.item(item_handle) {
                Item::Const(constant) if constant.type_reference.is_valid() => {
                    let expected_type = self
                        .dense_index
                        .item_slot(item_handle)
                        .and_then(|slot| self.typed.item_type(slot));
                    let initializer = constant.value();
                    if initializer.is_valid() {
                        let _ = self.type_constant_initializer(constant, expected_type);
                    }
                }
                Item::Machine(machine) => {
                    self.type_machine_body(machine, symbol);
                }
                Item::Conformance(conformance) => {
                    let conf_sym = symbol.map_or(0, SymbolId::raw);
                    let saved_lifetimes = self.push_lifetimes(&conformance.lifetime_parameters);
                    let saved_generics = self.push_existing_owner_generic_params(conf_sym);
                    let saved_states = self.active_machine_states.len();
                    for (ordinal, member) in self
                        .ast
                        .items
                        .conformance_members(conformance.members)
                        .iter()
                        .enumerate()
                    {
                        if let ConformanceMember::Machine(machine)
                        | ConformanceMember::TraitDefault { machine, .. }
                        | ConformanceMember::Synthesized(machine) = member
                        {
                            let member_owner = self
                                .resolved
                                .conformance_member_symbol(conf_sym, ordinal)
                                .map_or(conf_sym, SymbolId::raw);
                            let sig_ty = self.lower_machine_signature(machine, member_owner);
                            self.active_machine_states
                                .push((machine.name.as_str(self.ast), sig_ty));
                        }
                    }
                    for member in self.ast.items.conformance_members(conformance.members) {
                        if let ConformanceMember::Machine(machine)
                        | ConformanceMember::TraitDefault { machine, .. }
                        | ConformanceMember::Synthesized(machine) = member
                        {
                            self.type_machine_body(machine, None);
                        }
                    }
                    self.active_machine_states.truncate(saved_states);
                    self.active_generic_params.truncate(saved_generics);
                    self.active_lifetimes.truncate(saved_lifetimes);
                }
                Item::Trait(trait_def) => {
                    let trait_sym = symbol.map_or(0, SymbolId::raw);
                    let saved_lifetimes = self.push_lifetimes(&trait_def.lifetime_parameters);
                    let saved_generics = self.push_existing_owner_generic_params(trait_sym);
                    self.type_proof_facts(trait_def.requires_facts);
                    for &sig_handle in self.ast.items.state_signatures(trait_def.machines) {
                        let sig = self.ast.items.state_signature(sig_handle);
                        if let Some(default_body) = sig.default_body {
                            let saved_method_params = self.push_existing_owner_generic_params(
                                Self::signature_generic_owner(sig.name.source_span()),
                            );
                            let saved_method_lifetimes =
                                self.push_lifetimes(&sig.lifetime_parameters);
                            let saved_locals = self.local_bindings.len();
                            for &param_handle in self.ast.items.state_parameters(sig.parameters) {
                                let param = self.ast.items.state_parameter(param_handle);
                                let param_ty = self
                                    .lower_type_reference(
                                        param.type_reference,
                                        param.name.source_span(),
                                    )
                                    .unwrap_or(TypeId::UNIT);
                                self.local_bindings.push(LocalBindingEntry {
                                    symbol_id: None,
                                    name_text: param.name.as_str(self.ast).to_owned(),
                                    type_id: param_ty,
                                    domain: None,
                                    is_parameter: true,
                                });
                            }
                            let return_ty = self
                                .lower_type_reference(sig.return_type, sig.name.source_span())
                                .unwrap_or(TypeId::UNIT);
                            self.type_contracts(sig.contracts, return_ty);
                            for &stmt_handle in self.ast.items.statements(default_body.statements) {
                                self.type_statement(stmt_handle, return_ty);
                            }
                            self.local_bindings.truncate(saved_locals);
                            self.active_generic_params.truncate(saved_method_params);
                            self.active_lifetimes.truncate(saved_method_lifetimes);
                        }
                    }
                    self.active_generic_params.truncate(saved_generics);
                    self.active_lifetimes.truncate(saved_lifetimes);
                }
                Item::Domain(domain) => {
                    let domain_sym = symbol.map_or(0, SymbolId::raw);
                    let saved_generics = self.push_existing_owner_generic_params(domain_sym);
                    let saved_locals = self.local_bindings.len();
                    if domain.target_type.is_valid()
                        && let Some(target_ty) =
                            self.lower_type_reference(domain.target_type, domain.name.source_span())
                    {
                        self.local_bindings.push(LocalBindingEntry {
                            symbol_id: None,
                            name_text: "self".to_owned(),
                            type_id: target_ty,
                            domain: None,
                            is_parameter: true,
                        });
                    }
                    self.type_proof_facts(domain.facts);
                    self.local_bindings.truncate(saved_locals);
                    self.active_generic_params.truncate(saved_generics);
                }
                Item::Measure(measure) => {
                    let saved_locals = self.local_bindings.len();
                    if measure.parameter.is_valid() {
                        let param = self.ast.items.state_parameter(measure.parameter);
                        let param_ty = self
                            .lower_type_reference(param.type_reference, param.name.source_span())
                            .unwrap_or(TypeId::UNIT);
                        self.local_bindings.push(LocalBindingEntry {
                            symbol_id: None,
                            name_text: param.name.as_str(self.ast).to_owned(),
                            type_id: param_ty,
                            domain: None,
                            is_parameter: true,
                        });
                    } else if let Some(owner_ident) =
                        self.ast.items.identifier_path_members(measure.name).first()
                        && let Some(owner_sym) =
                            self.lookup_data_symbol_by_name(owner_ident.as_str(self.ast))
                    {
                        let fields: Vec<(String, TypeId)> = self
                            .data_fields
                            .iter()
                            .filter(|entry| entry.owner_symbol == owner_sym)
                            .map(|entry| (entry.field_name.to_owned(), entry.field_type))
                            .collect();
                        for (field_name, field_type) in fields {
                            self.local_bindings.push(LocalBindingEntry {
                                symbol_id: None,
                                name_text: field_name,
                                type_id: field_type,
                                domain: None,
                                is_parameter: true,
                            });
                        }
                    }
                    let return_ty = if measure.return_type.is_valid() {
                        self.lower_type_reference(measure.return_type, SourceSpan::default())
                    } else {
                        None
                    };
                    for &expr_handle in self.ast.expressions.expression_handles(measure.body) {
                        let _ = self.type_expression_with_expected(expr_handle, return_ty);
                    }
                    self.local_bindings.truncate(saved_locals);
                }
                _ => {}
            }
        }
    }

    fn type_machine_body(&mut self, machine: &'input Machine, symbol: Option<SymbolId>) {
        let attached_owner = symbol
            .and_then(|machine_symbol| self.resolved.attached_owner(machine_symbol))
            .map(SymbolId::raw);
        let saved_owner_generics = attached_owner
            .map(|owner| self.push_existing_owner_generic_params(owner))
            .unwrap_or(self.active_generic_params.len());
        let saved_lifetimes = self.push_lifetimes(&machine.lifetime_parameters);
        let generic_owner = symbol.map_or(0, SymbolId::raw);
        let saved_generics = if generic_owner != 0
            && self
                .generic_params
                .iter()
                .any(|entry| entry.owner_symbol == generic_owner)
        {
            self.push_existing_owner_generic_params(generic_owner)
        } else {
            self.push_generic_parameters(generic_owner, machine.type_parameters)
        };

        let saved_states_len = self.active_machine_states.len();
        for &state_handle in self.ast.items.state_handles(machine.states) {
            let state = self.ast.items.state(state_handle);
            if !state.name.is_source_backed() {
                continue;
            }
            let state_name = state.name.as_str(self.ast);
            let mut param_types = Vec::new();
            for &param_handle in self.ast.items.state_parameters(state.parameters) {
                let param = self.ast.items.state_parameter(param_handle);
                let param_ty = self
                    .lower_type_reference(param.type_reference, param.name.source_span())
                    .unwrap_or(TypeId::UNIT);
                param_types.push(param_ty);
            }
            let return_ty = self
                .lower_type_reference(state.return_type, state.name.source_span())
                .unwrap_or(TypeId::UNIT);
            let state_sig = self.typed.type_pool.intern_machine(&param_types, return_ty);
            self.active_machine_states.push((state_name, state_sig));
        }
        for nested_handle in machine.nested_machines.handles() {
            if let Item::Machine(nested_machine) = self.ast.items.item(nested_handle)
                && let Some(&nested_entry_handle) =
                    self.ast.items.state_handles(nested_machine.states).first()
            {
                let nested_entry = self.ast.items.state(nested_entry_handle);
                let nested_name = nested_machine.name.as_str(self.ast);
                let mut param_types = Vec::new();
                for &param_handle in self.ast.items.state_parameters(nested_entry.parameters) {
                    let param = self.ast.items.state_parameter(param_handle);
                    let param_ty = self
                        .lower_type_reference(param.type_reference, param.name.source_span())
                        .unwrap_or(TypeId::UNIT);
                    param_types.push(param_ty);
                }
                let return_ty = self
                    .lower_type_reference(
                        nested_entry.return_type,
                        nested_machine.name.source_span(),
                    )
                    .unwrap_or(TypeId::UNIT);
                let nested_sig = self.typed.type_pool.intern_machine(&param_types, return_ty);
                self.active_machine_states.push((nested_name, nested_sig));
            }
        }

        let saved_machine_equations = self.active_type_equations.len();
        self.collect_type_equations_from_contracts(machine.contracts, generic_owner);

        for &state_handle in self.ast.items.state_handles(machine.states) {
            let state = self.ast.items.state(state_handle);
            self.receiving = refusals::ReceivingContext {
                machine: machine.name.as_str(self.ast),
                state: state.name.as_str(self.ast),
                local: None,
            };
            self.type_state_body(state);
            self.receiving = refusals::ReceivingContext::default();
        }

        // Type machine-level contracts and ranking clauses in the entry state's parameter scope.
        if let Some(&entry_handle) = self.ast.items.state_handles(machine.states).first() {
            let entry_state = self.ast.items.state(entry_handle);
            let saved_locals = self.local_bindings.len();
            for &param_handle in self.ast.items.state_parameters(entry_state.parameters) {
                let param = self.ast.items.state_parameter(param_handle);
                let param_ty = self
                    .lower_type_reference(param.type_reference, param.name.source_span())
                    .unwrap_or(TypeId::UNIT);
                self.local_bindings.push(LocalBindingEntry {
                    symbol_id: None,
                    name_text: param.name.as_str(self.ast).to_owned(),
                    type_id: param_ty,
                    domain: self.binding_domain(param.type_reference),
                    is_parameter: true,
                });
            }
            let entry_return_ty = self
                .lower_type_reference(entry_state.return_type, machine.name.source_span())
                .unwrap_or(TypeId::UNIT);
            self.type_contracts(machine.contracts, entry_return_ty);
            for &subject in self
                .ast
                .expressions
                .expression_handles(machine.ranking_subjects)
            {
                let _ = self.type_expression(subject, None);
            }
            if machine.ranking_range.is_valid() {
                let _ = self.type_expression(machine.ranking_range, None);
            }
            self.local_bindings.truncate(saved_locals);
        }

        // Type nested machines.
        for nested_handle in machine.nested_machines.handles() {
            if let Item::Machine(nested_machine) = self.ast.items.item(nested_handle) {
                let nested_sym = self.resolved.item_symbol(self.dense_index, nested_handle);
                self.type_machine_body(nested_machine, nested_sym);
            }
        }

        self.active_type_equations.truncate(saved_machine_equations);
        self.active_machine_states.truncate(saved_states_len);
        self.active_generic_params.truncate(saved_generics);
        self.active_lifetimes.truncate(saved_lifetimes);
        self.active_generic_params.truncate(saved_owner_generics);
    }

    fn collect_type_equations_from_contracts(
        &mut self,
        contracts: arena::HandleSpan<CapabilityContract>,
        owner_symbol: u32,
    ) {
        for contract in self.ast.items.capability_contracts(contracts) {
            if !matches!(contract.kind, CapabilityContractKind::Requires) {
                continue;
            }
            for fact in self.ast.items.proof_facts(contract.facts) {
                if let ProofFact::Expression(expr) = fact {
                    self.collect_active_type_equations_from_expr(*expr, owner_symbol, 0);
                }
            }
        }
    }

    fn collect_active_type_equations_from_expr(
        &mut self,
        expr: ExpressionHandle,
        owner_symbol: u32,
        depth: usize,
    ) {
        if !expr.is_valid() || depth >= 16 {
            return;
        }
        let ExpressionNode::Binary(binary) = self.ast.expressions.expression(expr) else {
            return;
        };
        match binary.operator {
            BinaryOperator::Or | BinaryOperator::And => {
                self.collect_active_type_equations_from_expr(binary.left, owner_symbol, depth + 1);
                self.collect_active_type_equations_from_expr(binary.right, owner_symbol, depth + 1);
            }
            BinaryOperator::Equal => {
                if let Some(left) = self.simple_identifier_text(binary.left)
                    && let Some(gp_ty) =
                        self.lookup_active_type_param_id(owner_symbol, left, binary.left)
                    && let Some(concrete) = self.lower_type_equation_rhs(binary.right)
                {
                    self.active_type_equations.push((gp_ty, concrete));
                } else if let Some(right) = self.simple_identifier_text(binary.right)
                    && let Some(gp_ty) =
                        self.lookup_active_type_param_id(owner_symbol, right, binary.right)
                    && let Some(concrete) = self.lower_type_equation_rhs(binary.left)
                {
                    self.active_type_equations.push((gp_ty, concrete));
                }
            }
            _ => {}
        }
    }

    fn lower_type_equation_rhs(&mut self, expr: ExpressionHandle) -> Option<TypeId> {
        let span = self.ast.expressions.source_span(expr);
        match self.ast.expressions.expression(expr) {
            ExpressionNode::TypeExpression(type_ref) => self.lower_type_reference(*type_ref, span),
            ExpressionNode::Name {
                members,
                application,
            } => {
                let idents = self.ast.expressions.identifier_path_members(*members);
                let leaf = idents.last().map(|ident| ident.as_str(self.ast))?;
                if application.is_none()
                    && let Some(builtin) = builtin_type_from_name(&mut self.typed.type_pool, leaf)
                {
                    return Some(builtin);
                }
                let sym_raw = self
                    .resolved
                    .expression_symbol(self.dense_index, expr)
                    .map(SymbolId::raw)
                    .or_else(|| self.lookup_data_symbol_by_name_in(leaf, span.source_id))?;
                if let Some(app) = application
                    && !app.arguments.is_empty()
                {
                    let mut lowered_args = Vec::with_capacity(app.arguments.len());
                    for arg in &app.arguments {
                        if let Some(arg_ty) = self.lower_static_machine_argument(arg, span) {
                            lowered_args.push(arg_ty.raw());
                        }
                    }
                    if lowered_args.len() == app.arguments.len() {
                        if self.find_alias(sym_raw).is_some() {
                            let expanded = self.resolve_alias_type(sym_raw, span)?;
                            let bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                sym_raw,
                                &lowered_args,
                            );
                            return Some(substitute_type(
                                &mut self.typed.type_pool,
                                expanded,
                                &bindings,
                            ));
                        }
                        return Some(
                            self.typed
                                .type_pool
                                .intern_generic_instance(sym_raw, &lowered_args),
                        );
                    }
                }
                if self.find_alias(sym_raw).is_some() {
                    return self.resolve_alias_type(sym_raw, span);
                }
                Some(self.typed.type_pool.intern_data(sym_raw))
            }
            _ => {
                let name = self.simple_identifier_text(expr)?;
                builtin_type_from_name(&mut self.typed.type_pool, name)
            }
        }
    }

    fn lookup_active_type_param_id(
        &mut self,
        owner_symbol: u32,
        name: &str,
        expr: ExpressionHandle,
    ) -> Option<TypeId> {
        let entry_idx = self.generic_params.iter().rposition(|entry| {
            !entry.is_const
                && entry.param_name == name
                && (entry.owner_symbol == owner_symbol
                    || self.active_generic_params.iter().any(|active| {
                        active.owner_symbol == entry.owner_symbol
                            && active.param_index == entry.param_index
                    }))
        })?;
        let param_sym = if let Some(existing) = self.generic_params[entry_idx].param_symbol {
            existing
        } else {
            let resolved_sym = self
                .resolved
                .expression_symbol(self.dense_index, expr)
                .or_else(|| {
                    if let ExpressionNode::TypeExpression(type_ref) =
                        self.ast.expressions.expression(expr)
                    {
                        self.resolved.type_symbol(self.dense_index, *type_ref)
                    } else {
                        None
                    }
                })?;
            self.generic_params[entry_idx].param_symbol = Some(resolved_sym);
            resolved_sym
        };
        Some(self.typed.type_pool.intern(
            TypeKind::GenericParam,
            param_sym.raw(),
            self.generic_params[entry_idx].param_index,
            0,
        ))
    }

    fn type_contracts(
        &mut self,
        contracts: arena::HandleSpan<CapabilityContract>,
        return_type: TypeId,
    ) {
        for contract in self.ast.items.capability_contracts(contracts) {
            let saved_locals = self.local_bindings.len();
            let is_ensures = matches!(
                contract.kind,
                CapabilityContractKind::Ensures
                    | CapabilityContractKind::EnsuresForResultCase { .. }
            );
            if let Some(binding) = &contract.binding {
                self.local_bindings.push(LocalBindingEntry {
                    symbol_id: None,
                    name_text: binding.as_str(self.ast).to_owned(),
                    type_id: if is_ensures {
                        return_type
                    } else {
                        TypeId::UNIT
                    },
                    domain: None,
                    is_parameter: false,
                });
            }
            if is_ensures {
                self.local_bindings.push(LocalBindingEntry {
                    symbol_id: None,
                    name_text: "result".to_owned(),
                    type_id: return_type,
                    domain: None,
                    is_parameter: false,
                });
            }
            let saved_in_contract = self.in_contract;
            self.in_contract = true;
            self.type_proof_facts(contract.facts);
            self.in_contract = saved_in_contract;
            self.local_bindings.truncate(saved_locals);
        }
    }

    fn type_proof_facts(&mut self, facts: arena::HandleSpan<ProofFact>) {
        let saved_in_contract = self.in_contract;
        self.in_contract = true;
        for fact in self.ast.items.proof_facts(facts) {
            match fact {
                ProofFact::Expression(expr) => {
                    if expr.is_valid() {
                        self.check_bool_condition(*expr);
                    }
                }
                ProofFact::Membership(membership) => {
                    if membership.value.is_valid() {
                        let _ = self.type_expression(membership.value, None);
                    }
                    for &arg in self
                        .ast
                        .type_references
                        .type_reference_handles(membership.domain_arguments)
                    {
                        let _ = self.lower_type_reference(arg, SourceSpan::default());
                    }
                }
            }
        }
        self.in_contract = saved_in_contract;
    }

    fn type_state_body(&mut self, state: &State) {
        let saved_scope_depth = self.local_bindings.len();
        let saved_param_lifetimes = std::mem::take(&mut self.state_parameter_lifetimes);
        let saved_binding_type_refs = std::mem::take(&mut self.state_binding_type_refs);
        let saved_return_lifetime = self.state_return_lifetime.take();
        let saved_return_type_ref = self.state_return_type_ref;
        let saved_return_has_declared_lifetime = self.state_return_has_declared_lifetime;
        let saved_domain_constraints = std::mem::take(&mut self.state_domain_constraints);
        self.state_return_lifetime = self.reference_lifetime(state.return_type);
        self.state_return_type_ref = state.return_type;
        self.state_return_has_declared_lifetime =
            self.type_ref_has_declared_lifetime(state.return_type);

        for &parameter_handle in self.ast.items.state_parameters(state.parameters) {
            let parameter = self.ast.items.state_parameter(parameter_handle);
            let parameter_type = self
                .lower_type_reference(parameter.type_reference, parameter.name.source_span())
                .unwrap_or(TypeId::UNIT);
            if let TypeReferenceNode::Constrained { constraints, .. } = self
                .ast
                .type_references
                .type_reference(parameter.type_reference)
            {
                let carrier = self.typed.type_pool.peel_references(parameter_type);
                if let Some(row) = self.typed.type_pool.row(carrier)
                    && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                {
                    let base_owner = row.data_first;
                    for (ordinal, domain_constraint) in self
                        .ast
                        .type_references
                        .constraints(*constraints)
                        .iter()
                        .enumerate()
                    {
                        let mut lowered_args = Vec::new();
                        for &arg in self
                            .ast
                            .type_references
                            .type_reference_handles(domain_constraint.arguments)
                        {
                            if let Some(arg_ty) =
                                self.lower_type_reference(arg, parameter.name.source_span())
                            {
                                lowered_args.push(arg_ty);
                            }
                        }
                        if let Some(domain_sym) = self
                            .resolved
                            .constraint_domain(self.dense_index, parameter.type_reference, ordinal)
                            .map(SymbolId::raw)
                        {
                            self.state_domain_constraints.push((
                                base_owner,
                                domain_sym,
                                lowered_args,
                            ));
                        }
                    }
                }
            }
            let param_name = parameter.name.as_str(self.ast);
            let param_lt = self.reference_lifetime(parameter.type_reference);
            self.state_parameter_lifetimes.push((param_name, param_lt));
            if parameter.type_reference.is_valid() {
                self.state_binding_type_refs
                    .push((param_name, parameter.type_reference));
            }
            self.local_bindings.push(LocalBindingEntry {
                symbol_id: None,
                name_text: param_name.to_owned(),
                type_id: parameter_type,
                domain: self.binding_domain(parameter.type_reference),
                is_parameter: true,
            });
        }
        let return_type = self
            .lower_type_reference(state.return_type, state.name.source_span())
            .unwrap_or(TypeId::UNIT);

        let saved_state_equations = self.active_type_equations.len();
        self.collect_type_equations_from_contracts(state.contracts, 0);
        self.type_contracts(state.contracts, return_type);
        for &statement_handle in self.ast.items.statements(state.statements) {
            self.type_statement(statement_handle, return_type);
        }
        self.active_type_equations.truncate(saved_state_equations);
        self.local_bindings.truncate(saved_scope_depth);
        self.state_parameter_lifetimes = saved_param_lifetimes;
        self.state_binding_type_refs = saved_binding_type_refs;
        self.state_return_lifetime = saved_return_lifetime;
        self.state_return_type_ref = saved_return_type_ref;
        self.state_return_has_declared_lifetime = saved_return_has_declared_lifetime;
        self.state_domain_constraints = saved_domain_constraints;
    }

    fn domain_definition(&self, symbol: SymbolId) -> Option<&DomainDefinition> {
        self.ast.roots.items.iter().find_map(|&item| {
            if let Item::Domain(domain) = self.ast.items.item(item)
                && self.resolved.item_symbol(self.dense_index, item) == Some(symbol)
            {
                return Some(domain);
            }
            None
        })
    }

    fn is_pure_nominal_domain(&self, domain_sym: SymbolId) -> bool {
        self.domain_definition(domain_sym)
            .is_some_and(|domain| self.ast.items.proof_facts(domain.facts).is_empty())
    }

    fn collect_simple_param_bounds(
        &self,
        contracts: arena::HandleSpan<CapabilityContract>,
        param_names: &[String],
    ) -> Vec<(usize, bool, u64)> {
        // Returns `(param_index, is_upper_bound, bound_value)` for `param <= K` / `param >= K`.
        let mut out = Vec::new();
        let mut stack: Vec<ExpressionHandle> = Vec::new();
        for contract in self.ast.items.capability_contracts(contracts) {
            if !matches!(contract.kind, CapabilityContractKind::Requires) {
                continue;
            }
            for fact in self.ast.items.proof_facts(contract.facts) {
                if let ProofFact::Expression(expr) = fact
                    && expr.is_valid()
                {
                    stack.push(*expr);
                }
            }
        }
        while let Some(expr) = stack.pop() {
            match self.ast.expressions.expression(expr) {
                ExpressionNode::Binary(bin) if bin.operator == BinaryOperator::And => {
                    stack.push(bin.left);
                    stack.push(bin.right);
                }
                ExpressionNode::Binary(bin)
                    if matches!(
                        bin.operator,
                        BinaryOperator::LessOrEqual | BinaryOperator::GreaterOrEqual
                    ) =>
                {
                    let is_upper = bin.operator == BinaryOperator::LessOrEqual;
                    if let ExpressionNode::Name { members, .. } =
                        self.ast.expressions.expression(bin.left)
                        && let [ident] = self.ast.expressions.identifier_path_members(*members)
                        && let Some(pos) = param_names
                            .iter()
                            .position(|name| name == ident.as_str(self.ast))
                        && let ExpressionNode::Integer(lit) =
                            self.ast.expressions.expression(bin.right)
                        && let Some(bound) = lit.value_u64()
                    {
                        out.push((pos, is_upper, bound));
                    }
                }
                _ => {}
            }
        }
        out
    }

    fn conformance_member_domains_compatible(
        &mut self,
        trait_sig_handle: syntax_trees::item::StateSignatureHandle,
        member_machine: &Machine,
        trait_bindings: &[(u32, TypeId)],
    ) -> bool {
        let trait_sig = self.ast.items.state_signature(trait_sig_handle);
        let Some(&first_state_handle) = self.ast.items.state_handles(member_machine.states).first()
        else {
            return true;
        };
        let first_state = self.ast.items.state(first_state_handle);
        let exp_params = self.ast.items.state_parameters(trait_sig.parameters);
        let act_params = self.ast.items.state_parameters(first_state.parameters);
        if exp_params.len() != act_params.len() {
            return true;
        }
        let span = member_machine.name.source_span();
        for (&exp_param, &act_param) in exp_params.iter().zip(act_params.iter()) {
            let exp_ref = self.ast.items.state_parameter(exp_param).type_reference;
            let act_ref = self.ast.items.state_parameter(act_param).type_reference;
            if !self.type_ref_domains_compatible(exp_ref, act_ref, trait_bindings, span, 0) {
                return false;
            }
        }
        self.type_ref_domains_compatible(
            trait_sig.return_type,
            first_state.return_type,
            trait_bindings,
            span,
            0,
        )
    }

    fn type_ref_domains_compatible(
        &mut self,
        expected_ref: TypeReferenceHandle,
        actual_ref: TypeReferenceHandle,
        trait_bindings: &[(u32, TypeId)],
        fallback_span: SourceSpan,
        depth: u8,
    ) -> bool {
        if depth > 12 || !expected_ref.is_valid() || !actual_ref.is_valid() {
            return true;
        }
        match (
            self.ast.type_references.type_reference(expected_ref),
            self.ast.type_references.type_reference(actual_ref),
        ) {
            (
                TypeReferenceNode::Constrained {
                    base_type: exp_base,
                    constraints: exp_constraints,
                },
                TypeReferenceNode::Constrained {
                    base_type: act_base,
                    constraints: act_constraints,
                },
            ) => {
                let exp_list = self.ast.type_references.constraints(*exp_constraints);
                let act_list = self.ast.type_references.constraints(*act_constraints);
                if exp_list.len() != act_list.len() {
                    return false;
                }
                for (ordinal, (exp_c, act_c)) in exp_list.iter().zip(act_list.iter()).enumerate() {
                    let expected_domain =
                        self.resolved
                            .constraint_domain(self.dense_index, expected_ref, ordinal);
                    let actual_domain =
                        self.resolved
                            .constraint_domain(self.dense_index, actual_ref, ordinal);
                    if expected_domain.is_none() || expected_domain != actual_domain {
                        return false;
                    }
                    let exp_args: Vec<TypeReferenceHandle> = self
                        .ast
                        .type_references
                        .type_reference_handles(exp_c.arguments)
                        .to_vec();
                    let act_args: Vec<TypeReferenceHandle> = self
                        .ast
                        .type_references
                        .type_reference_handles(act_c.arguments)
                        .to_vec();
                    if exp_args.len() != act_args.len() {
                        return false;
                    }
                    for (ea, aa) in exp_args.into_iter().zip(act_args) {
                        let exp_ty = self.lower_type_reference(ea, fallback_span).map(|ty| {
                            substitute_type(&mut self.typed.type_pool, ty, trait_bindings)
                        });
                        let act_ty = self.lower_type_reference(aa, fallback_span);
                        if let (Some(e), Some(a)) = (exp_ty, act_ty)
                            && !self.types_compatible_for_conformance(e, a, 0)
                        {
                            return false;
                        }
                    }
                }
                self.type_ref_domains_compatible(
                    *exp_base,
                    *act_base,
                    trait_bindings,
                    fallback_span,
                    depth + 1,
                )
            }
            (TypeReferenceNode::Constrained { .. }, _)
            | (_, TypeReferenceNode::Constrained { .. }) => false,
            (
                TypeReferenceNode::Generic {
                    arguments: exp_args,
                    ..
                },
                TypeReferenceNode::Generic {
                    arguments: act_args,
                    ..
                },
            ) => {
                let exp_vec: Vec<TypeReferenceHandle> = self
                    .ast
                    .type_references
                    .type_reference_handles(*exp_args)
                    .to_vec();
                let act_vec: Vec<TypeReferenceHandle> = self
                    .ast
                    .type_references
                    .type_reference_handles(*act_args)
                    .to_vec();
                if exp_vec.len() != act_vec.len() {
                    return true;
                }
                exp_vec.into_iter().zip(act_vec).all(|(e, a)| {
                    self.type_ref_domains_compatible(e, a, trait_bindings, fallback_span, depth + 1)
                })
            }
            (
                TypeReferenceNode::Reference {
                    referee: exp_inner, ..
                },
                TypeReferenceNode::Reference {
                    referee: act_inner, ..
                },
            ) => self.type_ref_domains_compatible(
                *exp_inner,
                *act_inner,
                trait_bindings,
                fallback_span,
                depth + 1,
            ),
            (
                TypeReferenceNode::Slice {
                    element_type: exp_inner,
                },
                TypeReferenceNode::Slice {
                    element_type: act_inner,
                },
            )
            | (
                TypeReferenceNode::FixedArray {
                    element_type: exp_inner,
                    ..
                },
                TypeReferenceNode::FixedArray {
                    element_type: act_inner,
                    ..
                },
            ) => self.type_ref_domains_compatible(
                *exp_inner,
                *act_inner,
                trait_bindings,
                fallback_span,
                depth + 1,
            ),
            _ => true,
        }
    }

    fn conformance_member_requires_violation(
        &self,
        trait_sig_handle: syntax_trees::item::StateSignatureHandle,
        member_machine: &Machine,
    ) -> Option<String> {
        let trait_sig = self.ast.items.state_signature(trait_sig_handle);
        let trait_params: Vec<String> = self
            .ast
            .items
            .state_parameters(trait_sig.parameters)
            .iter()
            .map(|&parameter_handle| {
                self.ast
                    .items
                    .state_parameter(parameter_handle)
                    .name
                    .as_str(self.ast)
                    .to_owned()
            })
            .collect();
        let trait_bounds = self.collect_simple_param_bounds(trait_sig.contracts, &trait_params);
        let &first_state_handle = self
            .ast
            .items
            .state_handles(member_machine.states)
            .first()?;
        let first_state = self.ast.items.state(first_state_handle);
        let member_params: Vec<String> = self
            .ast
            .items
            .state_parameters(first_state.parameters)
            .iter()
            .map(|&parameter_handle| {
                self.ast
                    .items
                    .state_parameter(parameter_handle)
                    .name
                    .as_str(self.ast)
                    .to_owned()
            })
            .collect();
        let mut member_bounds =
            self.collect_simple_param_bounds(member_machine.contracts, &member_params);
        member_bounds
            .extend(self.collect_simple_param_bounds(first_state.contracts, &member_params));
        for &(parameter_index, is_upper, member_bound) in &member_bounds {
            if let Some(&(_, _, trait_bound)) =
                trait_bounds.iter().find(|&&(trait_index, trait_upper, _)| {
                    trait_index == parameter_index && trait_upper == is_upper
                })
            {
                if is_upper && member_bound < trait_bound {
                    let parameter_name = member_params
                        .get(parameter_index)
                        .map(String::as_str)
                        .unwrap_or("parameter");
                    return Some(format!("{parameter_name} <= {member_bound}"));
                }
                if !is_upper && member_bound > trait_bound {
                    let parameter_name = member_params
                        .get(parameter_index)
                        .map(String::as_str)
                        .unwrap_or("parameter");
                    return Some(format!("{parameter_name} >= {member_bound}"));
                }
            }
        }
        None
    }

    fn check_conformance_member_callback_binders(
        &mut self,
        trait_sig_handle: syntax_trees::item::StateSignatureHandle,
        member_machine: &Machine,
        trait_bindings: &[(u32, TypeId)],
        implementation_label: &str,
        method_name: &str,
        substituted_expected: TypeId,
        member_signature_type: TypeId,
    ) {
        let trait_sig = self.ast.items.state_signature(trait_sig_handle);
        let trait_outer_lifetimes: Vec<&str> = trait_sig
            .lifetime_parameters
            .iter()
            .map(|lifetime| lifetime.as_str(self.ast))
            .collect();
        let trait_type_params: Vec<_> = self
            .ast
            .items
            .type_parameters(trait_sig.type_parameters)
            .to_vec();
        let trait_outer_types: Vec<&str> = trait_type_params
            .iter()
            .map(|parameter| parameter.name.as_str(self.ast))
            .collect();

        let member_outer_lifetimes: Vec<&str> = member_machine
            .lifetime_parameters
            .iter()
            .map(|lifetime| lifetime.as_str(self.ast))
            .collect();
        let member_type_params: Vec<_> = self
            .ast
            .items
            .type_parameters(member_machine.type_parameters)
            .to_vec();
        let member_outer_types: Vec<&str> = member_type_params
            .iter()
            .map(|parameter| parameter.name.as_str(self.ast))
            .collect();

        for (trait_parameter, member_parameter) in
            trait_type_params.iter().zip(member_type_params.iter())
        {
            let (
                TypeParameterKind::Const {
                    type_reference: trait_binder_reference,
                },
                TypeParameterKind::Const {
                    type_reference: member_binder_reference,
                },
            ) = (&trait_parameter.kind, &member_parameter.kind)
            else {
                continue;
            };
            let Some(expected_binder) = self.canonicalize_callback_binder(
                *trait_binder_reference,
                &trait_outer_lifetimes,
                &trait_outer_types,
                trait_bindings,
                member_machine.name.source_span(),
            ) else {
                continue;
            };
            let Some(member_binder) = self.canonicalize_callback_binder(
                *member_binder_reference,
                &member_outer_lifetimes,
                &member_outer_types,
                &[],
                member_machine.name.source_span(),
            ) else {
                continue;
            };
            let member_binder_name = member_parameter.name.as_str(self.ast);
            if expected_binder.return_type != member_binder.return_type {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    member_machine.name.source_span(),
                    Some(substituted_expected),
                    Some(member_signature_type),
                    format!(
                        "requirement callback binder of `{method_name}` does not satisfy the callback binder of `{implementation_label}::{member_binder_name}`: its result type is not the binder's"
                    ),
                );
            } else if expected_binder.binder_lifetime_count != member_binder.binder_lifetime_count
                || expected_binder.parameters != member_binder.parameters
            {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    member_machine.name.source_span(),
                    Some(substituted_expected),
                    Some(member_signature_type),
                    format!(
                        "requirement callback binder of `{method_name}` does not satisfy the callback binder of `{implementation_label}::{member_binder_name}`: its parameter signature is not the binder's"
                    ),
                );
            }
        }
    }

    fn canonicalize_callback_binder(
        &mut self,
        binder_reference: TypeReferenceHandle,
        outer_lifetimes: &[&str],
        outer_types: &[&str],
        trait_bindings: &[(u32, TypeId)],
        fallback_span: SourceSpan,
    ) -> Option<CanonicalCallableBinder> {
        if !binder_reference.is_valid() {
            return None;
        }
        let (callable_sig_handle, alias_lifetime_subst, alias_type_subst) =
            match self.ast.type_references.type_reference(binder_reference) {
                TypeReferenceNode::Callable { signature } => (*signature, Vec::new(), Vec::new()),
                TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => {
                    let alias_symbol = self
                        .resolved
                        .type_symbol(self.dense_index, binder_reference)?;
                    let alias = self.ast.roots.items.iter().find_map(|&item_handle| {
                        if let Item::TypeAlias(alias) = self.ast.items.item(item_handle)
                            && self.resolved.item_symbol(self.dense_index, item_handle)
                                == Some(alias_symbol)
                        {
                            Some(alias)
                        } else {
                            None
                        }
                    })?;
                    if !alias.expansion.is_valid() {
                        return None;
                    }
                    let TypeReferenceNode::Callable { signature } =
                        self.ast.type_references.type_reference(alias.expansion)
                    else {
                        return None;
                    };
                    let (supplied_lifetimes, supplied_arguments) =
                        match self.ast.type_references.type_reference(binder_reference) {
                            TypeReferenceNode::Generic {
                                lifetime_arguments,
                                arguments,
                                ..
                            } => (
                                lifetime_arguments.as_slice(),
                                self.ast.type_references.type_reference_handles(*arguments),
                            ),
                            _ => (&[][..], &[][..]),
                        };
                    let lifetime_subst: Vec<(String, CanonicalLifetime)> = alias
                        .lifetime_parameters
                        .iter()
                        .zip(supplied_lifetimes.iter())
                        .map(|(alias_lifetime, supplied_lifetime)| {
                            let supplied_name = supplied_lifetime.as_str(self.ast);
                            let canonical = outer_lifetimes
                                .iter()
                                .position(|&outer| outer == supplied_name)
                                .map(CanonicalLifetime::Outer)
                                .unwrap_or_else(|| {
                                    CanonicalLifetime::Named(supplied_name.to_owned())
                                });
                            (alias_lifetime.as_str(self.ast).to_owned(), canonical)
                        })
                        .collect();
                    let alias_type_params: Vec<_> = self
                        .ast
                        .items
                        .type_parameters(alias.type_parameters)
                        .to_vec();
                    let supplied_args_vec: Vec<TypeReferenceHandle> = supplied_arguments.to_vec();
                    let mut type_subst: Vec<(String, CanonicalBinderType)> = Vec::new();
                    for (alias_param, supplied_arg) in
                        alias_type_params.iter().zip(supplied_args_vec.iter())
                    {
                        let canonical = self.canonicalize_binder_type(
                            *supplied_arg,
                            outer_lifetimes,
                            outer_types,
                            &[],
                            &[],
                            &[],
                            trait_bindings,
                            fallback_span,
                            0,
                        );
                        type_subst.push((alias_param.name.as_str(self.ast).to_owned(), canonical));
                    }
                    (*signature, lifetime_subst, type_subst)
                }
                _ => return None,
            };

        let callable_sig = self.ast.items.state_signature(callable_sig_handle);
        let binder_lifetimes: Vec<&str> = callable_sig
            .lifetime_parameters
            .iter()
            .map(|lifetime| lifetime.as_str(self.ast))
            .collect();
        let parameter_handles: Vec<_> = self
            .ast
            .items
            .state_parameters(callable_sig.parameters)
            .to_vec();
        let mut parameters = Vec::with_capacity(parameter_handles.len());
        for parameter_handle in parameter_handles {
            let parameter_type_ref = self
                .ast
                .items
                .state_parameter(parameter_handle)
                .type_reference;
            parameters.push(self.canonicalize_binder_type(
                parameter_type_ref,
                outer_lifetimes,
                outer_types,
                &binder_lifetimes,
                &alias_lifetime_subst,
                &alias_type_subst,
                trait_bindings,
                fallback_span,
                0,
            ));
        }
        let return_type = if callable_sig.return_type.is_valid() {
            self.canonicalize_binder_type(
                callable_sig.return_type,
                outer_lifetimes,
                outer_types,
                &binder_lifetimes,
                &alias_lifetime_subst,
                &alias_type_subst,
                trait_bindings,
                fallback_span,
                0,
            )
        } else {
            CanonicalBinderType::Unit
        };

        Some(CanonicalCallableBinder {
            binder_lifetime_count: binder_lifetimes.len(),
            parameters,
            return_type,
        })
    }

    fn canonicalize_binder_type(
        &mut self,
        type_ref: TypeReferenceHandle,
        outer_lifetimes: &[&str],
        outer_types: &[&str],
        binder_lifetimes: &[&str],
        alias_lifetime_subst: &[(String, CanonicalLifetime)],
        alias_type_subst: &[(String, CanonicalBinderType)],
        trait_bindings: &[(u32, TypeId)],
        fallback_span: SourceSpan,
        depth: usize,
    ) -> CanonicalBinderType {
        if !type_ref.is_valid() || depth > 16 {
            return CanonicalBinderType::Other;
        }
        match self.ast.type_references.type_reference(type_ref) {
            TypeReferenceNode::Unit => CanonicalBinderType::Unit,
            TypeReferenceNode::Constrained { base_type, .. } => self.canonicalize_binder_type(
                *base_type,
                outer_lifetimes,
                outer_types,
                binder_lifetimes,
                alias_lifetime_subst,
                alias_type_subst,
                trait_bindings,
                fallback_span,
                depth + 1,
            ),
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                let canonical_lifetime = match lifetime {
                    None => CanonicalLifetime::Elided,
                    Some(lifetime_ident) => {
                        let lifetime_name = lifetime_ident.as_str(self.ast);
                        if let Some(index) = binder_lifetimes
                            .iter()
                            .position(|&candidate| candidate == lifetime_name)
                        {
                            CanonicalLifetime::Binder(index)
                        } else if let Some((_, substituted)) = alias_lifetime_subst
                            .iter()
                            .find(|(alias_name, _)| alias_name == lifetime_name)
                        {
                            substituted.clone()
                        } else if let Some(index) = outer_lifetimes
                            .iter()
                            .position(|&candidate| candidate == lifetime_name)
                        {
                            CanonicalLifetime::Outer(index)
                        } else {
                            CanonicalLifetime::Named(lifetime_name.to_owned())
                        }
                    }
                };
                let canonical_referee = self.canonicalize_binder_type(
                    *referee,
                    outer_lifetimes,
                    outer_types,
                    binder_lifetimes,
                    alias_lifetime_subst,
                    alias_type_subst,
                    trait_bindings,
                    fallback_span,
                    depth + 1,
                );
                CanonicalBinderType::Reference {
                    access: *access,
                    lifetime: canonical_lifetime,
                    referee: Box::new(canonical_referee),
                }
            }
            TypeReferenceNode::Slice { element_type } => {
                let canonical_element = self.canonicalize_binder_type(
                    *element_type,
                    outer_lifetimes,
                    outer_types,
                    binder_lifetimes,
                    alias_lifetime_subst,
                    alias_type_subst,
                    trait_bindings,
                    fallback_span,
                    depth + 1,
                );
                CanonicalBinderType::Slice(Box::new(canonical_element))
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let canonical_element = self.canonicalize_binder_type(
                    *element_type,
                    outer_lifetimes,
                    outer_types,
                    binder_lifetimes,
                    alias_lifetime_subst,
                    alias_type_subst,
                    trait_bindings,
                    fallback_span,
                    depth + 1,
                );
                let canonical_length = match length {
                    FixedArrayLength::Literal(count) => Some(*count),
                    _ => None,
                };
                CanonicalBinderType::FixedArray {
                    element: Box::new(canonical_element),
                    length: canonical_length,
                }
            }
            TypeReferenceNode::Named(ident) => {
                let name = ident.as_str(self.ast);
                if let Some((_, substituted)) = alias_type_subst
                    .iter()
                    .find(|(alias_name, _)| alias_name == name)
                {
                    return substituted.clone();
                }
                if let Some(index) = outer_types.iter().position(|&candidate| candidate == name) {
                    return CanonicalBinderType::OuterTypeParam(index);
                }
                if let Some(symbol) = self.resolved.type_symbol(self.dense_index, type_ref)
                    && let Some(&(_, bound_type)) = trait_bindings
                        .iter()
                        .find(|&&(param_symbol, _)| param_symbol == symbol.raw())
                {
                    return CanonicalBinderType::Lowered(bound_type);
                }
                if let Some(lowered) = self.lower_type_reference(type_ref, fallback_span) {
                    return CanonicalBinderType::Lowered(lowered);
                }
                CanonicalBinderType::Named(name.to_owned())
            }
            TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                arguments,
            } => {
                let base = base_name.as_str(self.ast).to_owned();
                let canonical_lifetimes: Vec<CanonicalLifetime> = lifetime_arguments
                    .iter()
                    .map(|lifetime_ident| {
                        let lifetime_name = lifetime_ident.as_str(self.ast);
                        if let Some(index) = binder_lifetimes
                            .iter()
                            .position(|&candidate| candidate == lifetime_name)
                        {
                            CanonicalLifetime::Binder(index)
                        } else if let Some((_, substituted)) = alias_lifetime_subst
                            .iter()
                            .find(|(alias_name, _)| alias_name == lifetime_name)
                        {
                            substituted.clone()
                        } else if let Some(index) = outer_lifetimes
                            .iter()
                            .position(|&candidate| candidate == lifetime_name)
                        {
                            CanonicalLifetime::Outer(index)
                        } else {
                            CanonicalLifetime::Named(lifetime_name.to_owned())
                        }
                    })
                    .collect();
                let argument_handles: Vec<TypeReferenceHandle> = self
                    .ast
                    .type_references
                    .type_reference_handles(*arguments)
                    .to_vec();
                let canonical_arguments = argument_handles
                    .into_iter()
                    .map(|argument| {
                        self.canonicalize_binder_type(
                            argument,
                            outer_lifetimes,
                            outer_types,
                            binder_lifetimes,
                            alias_lifetime_subst,
                            alias_type_subst,
                            trait_bindings,
                            fallback_span,
                            depth + 1,
                        )
                    })
                    .collect();
                CanonicalBinderType::Generic {
                    base,
                    lifetimes: canonical_lifetimes,
                    arguments: canonical_arguments,
                }
            }
            _ => CanonicalBinderType::Other,
        }
    }

    fn collect_normalized_ensures_conjuncts(
        &self,
        contracts: arena::HandleSpan<CapabilityContract>,
        param_names: &[String],
    ) -> Vec<String> {
        fn normalize_expr(
            ast: &SyntaxTrees,
            expr: ExpressionHandle,
            param_names: &[String],
        ) -> String {
            match ast.expressions.expression(expr) {
                ExpressionNode::Name { members, .. } => {
                    let path = ast.expressions.identifier_path_members(*members);
                    if path.len() == 1 {
                        let name = path[0].as_str(ast);
                        if let Some(pos) = param_names.iter().position(|p| p == name) {
                            return format!("$p{pos}");
                        }
                        return name.to_owned();
                    }
                    path.iter()
                        .map(|i| i.as_str(ast))
                        .collect::<Vec<_>>()
                        .join("::")
                }
                ExpressionNode::Integer(lit) => lit
                    .value_u64()
                    .map(|v| v.to_string())
                    .unwrap_or_else(|| "int".to_owned()),
                ExpressionNode::Binary(bin) => format!(
                    "({:?} {} {})",
                    bin.operator,
                    normalize_expr(ast, bin.left, param_names),
                    normalize_expr(ast, bin.right, param_names)
                ),
                _ => format!("?{expr:?}"),
            }
        }
        let mut out = Vec::new();
        let mut stack: Vec<ExpressionHandle> = Vec::new();
        for contract in self.ast.items.capability_contracts(contracts) {
            if !matches!(contract.kind, CapabilityContractKind::Ensures) {
                continue;
            }
            for fact in self.ast.items.proof_facts(contract.facts) {
                if let ProofFact::Expression(expr) = fact
                    && expr.is_valid()
                {
                    stack.push(*expr);
                }
            }
        }
        while let Some(expr) = stack.pop() {
            if let ExpressionNode::Binary(bin) = self.ast.expressions.expression(expr)
                && bin.operator == BinaryOperator::And
            {
                stack.push(bin.left);
                stack.push(bin.right);
            } else {
                out.push(normalize_expr(self.ast, expr, param_names));
            }
        }
        out
    }

    fn check_const_callable_ensures_for_signature(
        &mut self,
        sig_handle: syntax_trees::item::StateSignatureHandle,
        static_args: &[StaticMachineArgument],
        span: SourceSpan,
    ) {
        let sig = self.ast.items.state_signature(sig_handle);
        let type_params = self.ast.items.type_parameters(sig.type_parameters).to_vec();
        for (idx, tp) in type_params.iter().enumerate() {
            let syntax_trees::item::TypeParameterKind::Const { type_reference } = tp.kind else {
                continue;
            };
            let Some(static_arg) = static_args.get(idx) else {
                continue;
            };
            let Some(supplied) = self
                .resolved
                .static_argument_symbol(self.dense_index, static_arg)
            else {
                continue;
            };
            let Some(alias_symbol) = self.resolved.type_symbol(self.dense_index, type_reference)
            else {
                continue;
            };
            let expected_callable_sig = self.ast.roots.items.iter().find_map(|&item_handle| {
                if let Item::TypeAlias(alias) = self.ast.items.item(item_handle)
                    && self.resolved.item_symbol(self.dense_index, item_handle)
                        == Some(alias_symbol)
                    && alias.expansion.is_valid()
                    && let TypeReferenceNode::Callable { signature } =
                        self.ast.type_references.type_reference(alias.expansion)
                {
                    Some(*signature)
                } else {
                    None
                }
            });
            let Some(expected_sig_handle) = expected_callable_sig else {
                continue;
            };
            let expected_sig = self.ast.items.state_signature(expected_sig_handle);
            let expected_params: Vec<String> = self
                .ast
                .items
                .state_parameters(expected_sig.parameters)
                .iter()
                .map(|&h| {
                    self.ast
                        .items
                        .state_parameter(h)
                        .name
                        .as_str(self.ast)
                        .to_owned()
                })
                .collect();
            let expected_conjuncts =
                self.collect_normalized_ensures_conjuncts(expected_sig.contracts, &expected_params);
            if expected_conjuncts.is_empty() {
                continue;
            }
            let supplied_machine = self.ast.roots.items.iter().find_map(|&item_handle| {
                if let Item::Machine(m) = self.ast.items.item(item_handle)
                    && self.resolved.item_symbol(self.dense_index, item_handle) == Some(supplied)
                {
                    Some(m)
                } else {
                    None
                }
            });
            let Some(machine) = supplied_machine else {
                continue;
            };
            let Some(&first_state_handle) = self.ast.items.state_handles(machine.states).first()
            else {
                continue;
            };
            let first_state = self.ast.items.state(first_state_handle);
            let supplied_params: Vec<String> = self
                .ast
                .items
                .state_parameters(first_state.parameters)
                .iter()
                .map(|&h| {
                    self.ast
                        .items
                        .state_parameter(h)
                        .name
                        .as_str(self.ast)
                        .to_owned()
                })
                .collect();
            let mut supplied_conjuncts =
                self.collect_normalized_ensures_conjuncts(machine.contracts, &supplied_params);
            supplied_conjuncts.extend(
                self.collect_normalized_ensures_conjuncts(first_state.contracts, &supplied_params),
            );
            if expected_conjuncts
                .iter()
                .any(|req| !supplied_conjuncts.contains(req))
            {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    None,
                    None,
                    format!(
                        "cannot prove the normal return guarantee of `{}`",
                        machine.name.as_str(self.ast)
                    ),
                );
            }
        }
    }

    fn lookup_local(
        &self,
        symbol: Option<SymbolId>,
        name_text: &str,
    ) -> Option<&LocalBindingEntry> {
        self.local_bindings.iter().rev().find(|binding| {
            (symbol.is_some() && binding.symbol_id == symbol)
                || (!name_text.is_empty() && binding.name_text == name_text)
        })
    }

    fn binding_domain(&self, reference: TypeReferenceHandle) -> Option<SymbolId> {
        if !reference.is_valid() {
            return None;
        }
        match self.ast.type_references.type_reference(reference) {
            TypeReferenceNode::Constrained { .. } => self
                .resolved
                .constraint_domain(self.dense_index, reference, 0)
                .or_else(|| self.resolved.type_symbol(self.dense_index, reference)),
            TypeReferenceNode::Reference { referee, .. } => self.binding_domain(*referee),
            TypeReferenceNode::Generic { arguments, .. } => {
                if self
                    .resolved
                    .type_symbol(self.dense_index, reference)
                    .and_then(|symbol| self.resolved.intrinsic(symbol.raw()))
                    == Some(IntrinsicDeclaration::Atomic)
                    && let [inner] = self.ast.type_references.type_reference_handles(*arguments)
                {
                    self.binding_domain(*inner)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn named_binding(&self, value: ExpressionHandle) -> Option<&LocalBindingEntry> {
        let ExpressionNode::Name {
            members,
            application: None,
        } = self.ast.expressions.expression(value)
        else {
            return None;
        };
        let [name] = self.ast.expressions.identifier_path_members(*members) else {
            return None;
        };
        self.lookup_local(
            self.resolved.expression_symbol(self.dense_index, value),
            name.as_str(self.ast),
        )
    }

    // Match Stage 03 supplied_domain for expressions whose domain qualification is
    // directly known in Stage 03 (literals, entry/exit/carrier casts, membership
    // tests, and local/parameter bindings). Compound expressions (calls, binary/unary
    // ops, field/index reads, matches, blocks) return `None` here so Stage 05/06
    // verifies their domain qualification on the lowered form.
    fn known_supplied_domain(&self, value: ExpressionHandle) -> Option<Option<SymbolId>> {
        use language_core::cast_form::{CastEntryKind, CastForm};

        match self.ast.expressions.expression(value) {
            ExpressionNode::Cast(cast) => {
                if matches!(cast.form, CastForm::Entry(entry) if entry.kind == CastEntryKind::Add) {
                    self.resolved
                        .expression_symbol(self.dense_index, value)
                        .map(Some)
                } else {
                    Some(None)
                }
            }
            ExpressionNode::Integer(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Membership(_) => Some(None),
            ExpressionNode::Name { .. } => self.named_binding(value).map(|binding| binding.domain),
            _ => None,
        }
    }

    fn supplied_domain(&self, value: ExpressionHandle) -> Option<SymbolId> {
        self.known_supplied_domain(value).flatten()
    }

    fn check_binding_domain(
        &mut self,
        carrier: TypeId,
        expected: Option<SymbolId>,
        value: ExpressionHandle,
        destination: Destination,
    ) {
        if matches!(
            self.typed.type_pool.kind(carrier),
            Some(TypeKind::Int | TypeKind::Bool | TypeKind::Float)
        ) && let Some(supplied) = self.known_supplied_domain(value)
            && supplied != expected
        {
            let kind = TypeRefusalKind::DomainConstraint;
            let message = self
                .binding_domain_message(expected, supplied, destination)
                .unwrap_or_else(|| {
                    self.refusal_message(
                        kind,
                        Some(carrier),
                        Some(carrier),
                        destination,
                        Some(value),
                    )
                });
            self.record_diagnostic(
                kind,
                self.ast.expressions.source_span(value),
                Some(carrier),
                Some(carrier),
                message,
            );
        }
    }

    fn type_statement(&mut self, handle: StatementHandle, return_type: TypeId) {
        match self.ast.statements.statement(handle) {
            StatementNode::LocalData(local) => {
                let annotated_type = if local.type_reference.is_valid() {
                    self.lower_type_reference(local.type_reference, local.name.source_span())
                } else {
                    None
                };
                let outer = self.receiving.local;
                let initializer_type = if local.initial_value.is_valid() {
                    self.receiving.local = Some(local.name.as_str(self.ast));
                    self.type_at_destination(
                        local.initial_value,
                        annotated_type,
                        Destination::Local(local.type_reference),
                    )
                } else {
                    None
                };
                let resolved_local_type = match (annotated_type, initializer_type) {
                    (Some(annotated), _) => Some(annotated),
                    (None, Some(inferred)) => Some(inferred),
                    (None, None) => {
                        self.record_refusal(
                            TypeRefusalKind::MissingAnnotation,
                            local.name.source_span(),
                            None,
                            None,
                        );
                        None
                    }
                };
                if let Some(local_type) = resolved_local_type {
                    if let Some(statement_slot) = self.dense_index.statement_slot(handle) {
                        let _ = self.typed.bind_local_type(statement_slot, local_type);
                    }
                    let domain = if local.type_reference.is_valid() {
                        let expected = self.binding_domain(local.type_reference);
                        if initializer_type.is_some() {
                            self.check_binding_domain(
                                local_type,
                                expected,
                                local.initial_value,
                                Destination::Local(local.type_reference),
                            );
                        }
                        expected
                    } else {
                        self.supplied_domain(local.initial_value)
                    };
                    if local.type_reference.is_valid() && local.initial_value.is_valid() {
                        self.check_struct_literal_field_lifetimes(
                            local.initial_value,
                            local.type_reference,
                            local_type,
                        );
                    }
                    let local_name = local.name.as_str(self.ast);
                    let local_lt = if local.type_reference.is_valid() {
                        self.state_binding_type_refs
                            .push((local_name, local.type_reference));
                        self.reference_lifetime(local.type_reference)
                    } else if local.initial_value.is_valid() {
                        self.expression_reference_lifetime(local.initial_value)
                    } else {
                        None
                    };
                    if local_lt.is_some() {
                        self.state_parameter_lifetimes.push((local_name, local_lt));
                    }
                    let local_symbol = self.resolved.local_symbol(self.dense_index, handle);
                    if let Some(symbol) = local_symbol {
                        self.bind_symbol_type(symbol, local_type);
                    }
                    self.local_bindings.push(LocalBindingEntry {
                        symbol_id: local_symbol,
                        name_text: local_name.to_owned(),
                        type_id: local_type,
                        domain,
                        is_parameter: false,
                    });
                    if !local.pattern_fields.is_empty() {
                        self.bind_pattern_fields(local_type, None, local.pattern_fields);
                    }
                    self.typed.metrics.local_bindings_indexed =
                        self.typed.metrics.local_bindings_indexed.saturating_add(1);
                }
                self.receiving.local = outer;
            }
            StatementNode::Assignment(assignment) => {
                if self.is_discard_assignment_target(assignment.target) {
                    let _ = self.type_expression(assignment.value, None);
                } else {
                    let target_type = self.type_expression(assignment.target, None);
                    if let Some(carrier) = self.type_at_destination(
                        assignment.value,
                        target_type,
                        Destination::Assignment,
                    ) && let Some(binding) = self.named_binding(assignment.target)
                    {
                        self.check_binding_domain(
                            carrier,
                            binding.domain,
                            assignment.value,
                            Destination::Assignment,
                        );
                    }
                }
            }
            StatementNode::Call(call) => {
                let _ = self.type_expression(call.expression, None);
            }
            StatementNode::Expression(expression) => {
                let _ = self.type_expression(*expression, None);
            }
            StatementNode::Transition(transition) => {
                let saved_scope_depth = self.local_bindings.len();
                let saved_equations = self.active_type_equations.len();
                let saved_variants = self.active_match_variants.len();
                for pattern in self.ast.statements.transition_patterns(transition.patterns) {
                    let subject_type = if pattern.subject.is_valid() {
                        self.type_expression(pattern.subject, None)
                    } else {
                        None
                    };
                    self.type_destructure_pattern(pattern.pattern, subject_type);
                }
                if let TransitionGuardNode::When(guard) = transition.guard {
                    self.check_bool_condition(guard);
                }
                for target_handle in transition.targets() {
                    self.type_transition_target(target_handle, return_type);
                }
                self.active_match_variants.truncate(saved_variants);
                self.active_type_equations.truncate(saved_equations);
                self.local_bindings.truncate(saved_scope_depth);
            }
            StatementNode::Dispatch(dispatch_handle) => {
                let dispatch = self.ast.statements.dispatch(*dispatch_handle);
                let mut subject_types = Vec::new();
                for &subject in self.ast.statements.expression_handles(dispatch.subjects) {
                    subject_types.push(self.type_expression(subject, None));
                }
                for arm in &dispatch.arms {
                    let saved_scope_depth = self.local_bindings.len();
                    let saved_equations = self.active_type_equations.len();
                    let saved_variants = self.active_match_variants.len();
                    for (slot_index, slot) in arm.patterns.iter().enumerate() {
                        let subject_type = subject_types.get(slot_index).copied().flatten();
                        self.type_match_pattern(slot.pattern, subject_type);
                    }
                    if let TransitionGuardNode::When(guard) = arm.guard {
                        self.check_bool_condition(guard);
                    }
                    self.type_transition_target(arm.target, return_type);
                    self.active_match_variants.truncate(saved_variants);
                    self.active_type_equations.truncate(saved_equations);
                    self.local_bindings.truncate(saved_scope_depth);
                }
            }
            StatementNode::AssemblyFact(fact) => {
                self.check_bool_condition(fact.expression);
            }
            StatementNode::ProofOutputBindingStatement(binding) => {
                let _ = self.type_expression(binding.call, None);
            }
            StatementNode::RootBinding(binding) => {
                if binding.receiver.is_valid() {
                    let _ = self.type_expression(binding.receiver, None);
                }
                if binding.implementation_operand.is_valid() {
                    let _ = self.type_expression(binding.implementation_operand, None);
                }
            }
            StatementNode::Assembly(asm_handle) => {
                let graph = self.ast.statements.assembly(*asm_handle);
                for block in self.ast.statements.assembly_blocks(graph.blocks) {
                    for &instruction in self
                        .ast
                        .statements
                        .assembly_instructions(block.instructions)
                    {
                        self.type_statement(instruction, return_type);
                    }
                }
            }
            StatementNode::AuthoredAssembly(_) => {}
        }
    }

    fn type_transition_target(
        &mut self,
        target_handle: syntax_trees::statement::TransitionTargetHandle,
        return_type: TypeId,
    ) {
        match self.ast.statements.transition_target(target_handle) {
            TransitionTargetNode::Value(expression) => {
                let _ =
                    self.type_at_destination(*expression, Some(return_type), Destination::Result);
                self.check_return_reference_lifetime(*expression, return_type);
            }
            TransitionTargetNode::Named(expression) => {
                let _ = self.type_expression(*expression, None);
            }
            TransitionTargetNode::Terminal => {}
        }
    }

    fn check_return_reference_lifetime(
        &mut self,
        expression: ExpressionHandle,
        return_type: TypeId,
    ) {
        if self.typed.type_pool.kind(return_type) != Some(TypeKind::Reference) {
            self.check_escaping_local_borrow_return(expression, return_type);
            if self.state_return_type_ref.is_valid() {
                self.check_struct_literal_field_lifetimes(
                    expression,
                    self.state_return_type_ref,
                    return_type,
                );
            }
            return;
        }
        self.typed.metrics.borrow_checks = self.typed.metrics.borrow_checks.saturating_add(1);
        if self.state_return_lifetime.is_some()
            && matches!(
                self.ast.expressions.expression(expression),
                ExpressionNode::Call(_)
            )
        {
            for source in self.returned_borrow_sources(expression) {
                self.check_reference_source(source, return_type);
            }
        } else {
            self.check_reference_source(expression, return_type);
        }
    }

    fn check_reference_source(&mut self, expression: ExpressionHandle, return_type: TypeId) {
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Name { members, .. } => {
                let Some(ret_lt) = self.state_return_lifetime else {
                    return;
                };
                if let Some(ident) = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()
                {
                    let name = ident.as_str(self.ast);
                    if let Some((_, param_lt_opt)) = self
                        .state_parameter_lifetimes
                        .iter()
                        .rev()
                        .find(|(param_name, _)| *param_name == name)
                    {
                        let compatible = match param_lt_opt {
                            Some(parameter) => {
                                *parameter == ret_lt || *parameter == LifetimeBinding::Static
                            }
                            None => false,
                        };
                        if !compatible {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidLifetimeArgument,
                                self.ast.expressions.source_span(expression),
                                Some(return_type),
                                None,
                                self.receiving.describe("a result lifetime relates the returned view to the input of that lifetime, but this input does not provide it".into()),
                            );
                        }
                    }
                }
            }
            ExpressionNode::Borrow(borrow) => {
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(borrow.target)
                    && let Some(ident) = self
                        .ast
                        .expressions
                        .identifier_path_members(*members)
                        .last()
                {
                    let name = ident.as_str(self.ast);
                    let is_local_non_param = self
                        .local_bindings
                        .iter()
                        .rev()
                        .find(|binding| binding.name_text == name)
                        .is_some_and(|binding| !binding.is_parameter);
                    if is_local_non_param {
                        self.record_refusal(
                            TypeRefusalKind::BorrowTarget,
                            self.ast.expressions.source_span(expression),
                            Some(return_type),
                            None,
                        );
                    }
                }
            }
            _ => {}
        }
    }

    fn peel_layout_storage_type_ref(
        &self,
        mut type_ref: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        for _ in 0..8 {
            if !type_ref.is_valid() {
                break;
            }
            match self.ast.type_references.type_reference(type_ref) {
                TypeReferenceNode::Constrained { base_type, .. } => type_ref = *base_type,
                TypeReferenceNode::Generic { arguments, .. }
                    if self
                        .resolved
                        .type_symbol(self.dense_index, type_ref)
                        .and_then(|sym| self.resolved.intrinsic(sym.raw()))
                        == Some(IntrinsicDeclaration::LayoutStorage) =>
                {
                    if let Some(&inner) = self
                        .ast
                        .type_references
                        .type_reference_handles(*arguments)
                        .first()
                    {
                        type_ref = inner;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        type_ref
    }

    fn data_field_type_ref_and_lifetime_map(
        &self,
        carrier_ref: TypeReferenceHandle,
    ) -> Option<(ItemHandle, Vec<(String, LifetimeBinding)>)> {
        let unwrapped = self.peel_layout_storage_type_ref(carrier_ref);
        let TypeReferenceNode::Generic {
            lifetime_arguments, ..
        } = self.ast.type_references.type_reference(unwrapped)
        else {
            return None;
        };
        if lifetime_arguments.is_empty() {
            return None;
        }
        let owner_sym = self.resolved.type_symbol(self.dense_index, unwrapped)?;
        let data_item = self.ast.roots.items.iter().copied().find(|&item| {
            self.resolved.item_symbol(self.dense_index, item) == Some(owner_sym)
                && matches!(self.ast.items.item(item), Item::Data(_))
        })?;
        let Item::Data(data_def) = self.ast.items.item(data_item) else {
            return None;
        };
        let mut map = Vec::new();
        for (lt_param, lt_arg) in data_def
            .lifetime_parameters
            .iter()
            .zip(lifetime_arguments.iter())
        {
            if let Some(binding) = self.lifetime_binding(lt_arg.as_str(self.ast)) {
                map.push((lt_param.as_str(self.ast).to_owned(), binding));
            }
        }
        (!map.is_empty()).then_some((data_item, map))
    }

    fn expression_reference_lifetime(&self, expr: ExpressionHandle) -> Option<LifetimeBinding> {
        if !expr.is_valid() {
            return None;
        }
        match self.ast.expressions.expression(expr) {
            ExpressionNode::Name { members, .. } => {
                let ident = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()?;
                let name = ident.as_str(self.ast);
                self.state_parameter_lifetimes
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| *binding_name == name)
                    .and_then(|(_, lt)| *lt)
            }
            ExpressionNode::Member(member) => {
                let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(member.receiver)
                else {
                    return None;
                };
                let ident = self
                    .ast
                    .expressions
                    .identifier_path_members(*members)
                    .last()?;
                let obj_name = ident.as_str(self.ast);
                let obj_type_ref = self
                    .state_binding_type_refs
                    .iter()
                    .rev()
                    .find(|(binding_name, _)| *binding_name == obj_name)
                    .map(|(_, tr)| *tr)?;
                let (data_item, lt_map) =
                    self.data_field_type_ref_and_lifetime_map(obj_type_ref)?;
                let Item::Data(data_def) = self.ast.items.item(data_item) else {
                    return None;
                };
                let field_name = member.member.as_str(self.ast);
                let field_type_ref = self
                    .ast
                    .items
                    .data_members(data_def.members)
                    .iter()
                    .find_map(|m| match m {
                        DataMember::Field(f) if f.name.as_str(self.ast) == field_name => {
                            Some(f.type_reference)
                        }
                        _ => None,
                    })?;
                let field_unwrapped = self.peel_layout_storage_type_ref(field_type_ref);
                if let TypeReferenceNode::Reference {
                    lifetime: Some(field_lt),
                    ..
                } = self.ast.type_references.type_reference(field_unwrapped)
                {
                    let lt_name = field_lt.as_str(self.ast);
                    lt_map
                        .iter()
                        .find(|(param, _)| param == lt_name)
                        .map(|(_, binding)| *binding)
                } else {
                    None
                }
            }
            ExpressionNode::Cast(cast)
                if matches!(cast.form, language_core::cast_form::CastForm::Entry(_)) =>
            {
                self.expression_reference_lifetime(cast.value)
            }
            _ => None,
        }
    }

    fn check_struct_literal_field_lifetimes(
        &mut self,
        expression: ExpressionHandle,
        expected_type_ref: TypeReferenceHandle,
        expected_type: TypeId,
    ) {
        if !expression.is_valid() || !expected_type_ref.is_valid() {
            return;
        }
        let ExpressionNode::StructLiteral(struct_literal) =
            self.ast.expressions.expression(expression)
        else {
            return;
        };
        let Some((data_item, lt_map)) =
            self.data_field_type_ref_and_lifetime_map(expected_type_ref)
        else {
            return;
        };
        let Item::Data(data_def) = self.ast.items.item(data_item) else {
            return;
        };
        let fields = self.ast.expressions.struct_fields(struct_literal.fields);
        let data_members = self.ast.items.data_members(data_def.members);
        for field in fields {
            let field_name = field.name.as_str(self.ast);
            let Some(field_type_ref) = data_members.iter().find_map(|m| match m {
                DataMember::Field(f) if f.name.as_str(self.ast) == field_name => {
                    Some(f.type_reference)
                }
                _ => None,
            }) else {
                continue;
            };
            let field_unwrapped = self.peel_layout_storage_type_ref(field_type_ref);
            let TypeReferenceNode::Reference {
                lifetime: Some(field_lt),
                ..
            } = self.ast.type_references.type_reference(field_unwrapped)
            else {
                continue;
            };
            let lt_name = field_lt.as_str(self.ast);
            let Some(expected_lt) = lt_map
                .iter()
                .find(|(param, _)| param == lt_name)
                .map(|(_, binding)| *binding)
            else {
                continue;
            };
            let Some(actual_lt) = self.expression_reference_lifetime(field.value) else {
                continue;
            };
            if let (LifetimeBinding::Parameter(exp_idx), LifetimeBinding::Parameter(act_idx)) =
                (expected_lt, actual_lt)
                && exp_idx != act_idx
            {
                let reason = self.receiving.describe(
                    "this view is of the region of another lifetime of the machine than the field it initializes names: nothing relates two lifetimes of one machine".to_owned(),
                );
                self.record_diagnostic(
                    TypeRefusalKind::InvalidLifetimeArgument,
                    self.ast.expressions.source_span(field.value),
                    Some(expected_type),
                    None,
                    reason,
                );
            }
        }
    }

    fn type_match_pattern(&mut self, pattern: MatchPattern, subject_type: Option<TypeId>) {
        match pattern {
            MatchPattern::Wildcard => {}
            MatchPattern::Value(value) => {
                // Domain pattern arm (e.g. `Cell::Ready -> ...`): if the pattern name resolves
                // to a declared domain, it refines the scrutinee without requiring a value match.
                if let ExpressionNode::Name { .. } = self.ast.expressions.expression(value)
                    && let Some(sym) = self.resolved.expression_symbol(self.dense_index, value)
                    && self.domain_carrier_types.contains_key(sym.raw())
                {
                    if let (Some(slot), Some(subj_ty)) =
                        (self.dense_index.expression_slot(value), subject_type)
                    {
                        let _ = self.typed.bind_expression_type(slot, subj_ty);
                    }
                    return;
                }
                let expected_pattern_type =
                    subject_type.map(|ty| self.typed.type_pool.peel_references(ty));
                let _ =
                    self.type_at_destination(value, expected_pattern_type, Destination::Pattern);
            }
            MatchPattern::Destructure(destructure) => {
                self.type_destructure_pattern(destructure, subject_type);
            }
        }
    }

    // A saved projection keeps the head that introduced the binding. Another
    // match on the same sum can be active when the binding is read.
    fn pattern_variant(&self, head: ExpressionHandle) -> Option<(u32, &str)> {
        self.resolved_variant(head)
            .map(|variant| (variant.owner_symbol, variant.variant_name))
    }

    fn type_destructure_pattern(
        &mut self,
        destructure: TableDestructurePattern,
        subject_type: Option<TypeId>,
    ) {
        let mut pattern_type = subject_type;
        if destructure.application_type.is_valid()
            && let Some(lowered) =
                self.lower_type_reference(destructure.application_type, SourceSpan::default())
        {
            pattern_type = Some(lowered);
        }
        let mut variant_name = None;
        if destructure.head.is_valid() {
            variant_name = self
                .resolved_variant(destructure.head)
                .map(|variant| variant.variant_name);
            let head_type = if variant_name.is_some() {
                let expected = pattern_type.map(|ty| self.typed.type_pool.peel_references(ty));
                self.type_at_destination(destructure.head, expected, Destination::Pattern)
            } else {
                self.type_expression(destructure.head, pattern_type)
            };
            pattern_type = pattern_type.or(head_type);
        }
        if destructure.subject_binding.is_valid()
            && let ExpressionNode::Name { members, .. } =
                self.ast.expressions.expression(destructure.subject_binding)
            && let Some(ident) = self
                .ast
                .expressions
                .identifier_path_members(*members)
                .first()
        {
            let bound_ty = pattern_type.unwrap_or(TypeId::UNIT);
            let sym = self
                .resolved
                .expression_symbol(self.dense_index, destructure.subject_binding);
            if let Some(s) = sym {
                self.bind_symbol_type(s, bound_ty);
            }
            self.local_bindings.push(LocalBindingEntry {
                symbol_id: sym,
                name_text: ident.as_str(self.ast).to_owned(),
                type_id: bound_ty,
                domain: None,
                is_parameter: false,
            });
        }
        if let Some(target_ty) = pattern_type {
            if let Some(var_name) = variant_name {
                let carrier = self.typed.type_pool.peel_references(target_ty);
                if let Some(row) = self.typed.type_pool.row(carrier)
                    && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                {
                    self.active_match_variants
                        .push((row.data_first, var_name.to_owned()));
                }
                self.push_case_type_equations_for_variant(target_ty, var_name);
            }
            self.bind_pattern_fields(target_ty, variant_name, destructure.fields);
        } else {
            for field in self.ast.expressions.match_fields(destructure.fields) {
                match &field.action {
                    MatchFieldAction::Bind(bound_ident) => {
                        self.local_bindings.push(LocalBindingEntry {
                            symbol_id: None,
                            name_text: bound_ident.as_str(self.ast).to_owned(),
                            type_id: TypeId::UNIT,
                            domain: None,
                            is_parameter: false,
                        });
                    }
                    MatchFieldAction::Equal(value) => {
                        let _ = self.type_expression(*value, None);
                    }
                    MatchFieldAction::Waive => {}
                }
            }
        }
        if destructure.guard.is_valid() {
            self.check_bool_condition(destructure.guard);
        }
    }

    fn bind_pattern_fields(
        &mut self,
        target_type: TypeId,
        variant_name: Option<&str>,
        fields: arena::HandleSpan<syntax_trees::expression::TableMatchField>,
    ) {
        let carrier = self.typed.type_pool.peel_references(target_type);
        let (owner_symbol, bindings) = match self.typed.type_pool.row(carrier) {
            Some(row) if row.kind == TypeKind::Data => (Some(row.data_first), Vec::new()),
            Some(row) if row.kind == TypeKind::GenericInstance => {
                let type_args = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                let bindings =
                    generic_bindings_for_owner(&self.generic_params, row.data_first, &type_args);
                (Some(row.data_first), bindings)
            }
            _ => (None, Vec::new()),
        };

        for (position, field) in self.ast.expressions.match_fields(fields).iter().enumerate() {
            let field_name = field.member.as_str(self.ast);
            let raw_field_type = owner_symbol.and_then(|owner| {
                if let Some(var_name) = variant_name
                    && let Some(variant) = self.lookup_variant_by_owner_and_name(owner, var_name)
                {
                    return variant
                        .fields
                        .iter()
                        .find(|pf| {
                            (!field_name.is_empty() && pf.field_name == field_name)
                                || (field_name.is_empty() && pf.field_index == position as u32)
                        })
                        .map(|pf| pf.field_type);
                }
                if !field_name.is_empty() {
                    self.lookup_data_field_by_name(owner, field_name)
                        .map(|(_, ty)| ty)
                } else {
                    self.lookup_data_field_by_position(owner, position as u32)
                        .map(|(_, ty)| ty)
                }
            });
            let field_type =
                raw_field_type.map(|ty| substitute_type(&mut self.typed.type_pool, ty, &bindings));
            match &field.action {
                MatchFieldAction::Bind(bound_ident) => {
                    self.local_bindings.push(LocalBindingEntry {
                        symbol_id: None,
                        name_text: bound_ident.as_str(self.ast).to_owned(),
                        type_id: field_type.unwrap_or(TypeId::UNIT),
                        domain: None,
                        is_parameter: false,
                    });
                }
                MatchFieldAction::Equal(value) => {
                    let _ = self.type_expression_with_expected(*value, field_type);
                }
                MatchFieldAction::Waive => {}
            }
        }
    }

    fn check_bool_condition(&mut self, expression: ExpressionHandle) {
        let Some(condition_type) = self.type_expression(expression, Some(TypeId::BOOL)) else {
            return;
        };
        if condition_type != TypeId::BOOL && condition_type != TypeId::NEVER {
            self.record_refusal(
                TypeRefusalKind::NonBoolCondition,
                self.ast.expressions.source_span(expression),
                Some(TypeId::BOOL),
                Some(condition_type),
            );
        }
    }

    fn type_expression_with_expected(
        &mut self,
        expression: ExpressionHandle,
        expected_type: Option<TypeId>,
    ) -> Option<TypeId> {
        self.type_at_destination(expression, expected_type, Destination::Value)
    }

    fn type_at_destination(
        &mut self,
        expression: ExpressionHandle,
        expected_type: Option<TypeId>,
        destination: Destination,
    ) -> Option<TypeId> {
        let actual_type =
            self.type_expression_in_context(expression, expected_type, destination)?;
        let Some(expected) = expected_type else {
            return Some(actual_type);
        };
        self.apply_at_destination(expression, expected, actual_type, destination)
    }

    fn apply_expected_type(
        &mut self,
        expression: ExpressionHandle,
        expected: TypeId,
        actual: TypeId,
    ) -> Option<TypeId> {
        self.apply_at_destination(expression, expected, actual, Destination::Value)
    }

    // Dependent integer expressions may still need preparation. A selected
    // implementation is already a nominal identity, including its arguments.
    fn const_arguments_compatible(&self, expected: TypeId, actual: TypeId) -> bool {
        let pool = &self.typed.type_pool;
        match (pool.kind(expected), pool.kind(actual)) {
            (None, _) | (_, None) => false,
            (Some(TypeKind::ConstInteger), Some(TypeKind::ConstInteger)) => expected == actual,
            _ if self.implementation_argument(expected) || self.implementation_argument(actual) => {
                expected == actual
            }
            _ => true,
        }
    }

    fn implementation_argument(&self, argument: TypeId) -> bool {
        self.typed.type_pool.row(argument).is_some_and(|row| {
            matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                && self.conformance_owners.contains(&row.data_first)
        })
    }

    fn apply_at_destination(
        &mut self,
        expression: ExpressionHandle,
        expected: TypeId,
        actual: TypeId,
        destination: Destination,
    ) -> Option<TypeId> {
        if expected == actual {
            return Some(expected);
        }
        let expression_slot = self.dense_index.expression_slot(expression);
        if self.is_never_type(actual) {
            if let Some(slot) = expression_slot {
                self.typed.record_coercion(CoercionEntry {
                    expression_slot: slot,
                    kind: CoercionKind::NeverToExpected,
                    source_type: actual,
                    target_type: expected,
                });
            }
            return Some(expected);
        }
        match (
            self.typed.type_pool.kind(expected),
            self.typed.type_pool.kind(actual),
        ) {
            (Some(TypeKind::Int), Some(TypeKind::UntypedInt)) => {
                if let Some(slot) = expression_slot {
                    let _ = self.typed.bind_expression_type(slot, expected);
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedIntMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
            (Some(TypeKind::Float), Some(TypeKind::UntypedFloat | TypeKind::UntypedInt)) => {
                if let Some(slot) = expression_slot {
                    let _ = self.typed.bind_expression_type(slot, expected);
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedFloatMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
            _ => {}
        }

        // Read-only byte-pool string literal `"..."` coerces to `@[u8]` / `@'a [u8]` or `[u8; N]`.
        if actual == TypeId::STR
            && (self.is_shared_u8_slice(expected)
                || self.typed.type_pool.row(expected).is_some_and(|row| {
                    row.kind == TypeKind::Array && TypeId::new(row.data_first) == Some(TypeId::U8)
                }))
        {
            if let Some(slot) = expression_slot {
                let _ = self.typed.bind_expression_type(slot, expected);
            }
            return Some(expected);
        }

        // Mutable-to-shared reference reborrow coercion, existential reference opening
        // (`@mutable T` -> `@mutable some S`), and shared auto-borrow of temporary values (`T` -> `@T`).
        if let (Some(expected_row), Some(actual_row)) = (
            self.typed.type_pool.row(expected),
            self.typed.type_pool.row(actual),
        ) {
            if expected_row.kind == TypeKind::Reference
                && actual_row.kind == TypeKind::Reference
                && expected_row.data_first == actual_row.data_first
                && expected_row.data_second == REFERENCE_ACCESS_SHARED
                && actual_row.data_second == REFERENCE_ACCESS_MUTABLE
            {
                if let Some(slot) = expression_slot {
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::MutableToSharedReference,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Reference
                && actual_row.kind == TypeKind::Reference
                && (expected_row.data_second == actual_row.data_second
                    || (expected_row.data_second == REFERENCE_ACCESS_SHARED
                        && actual_row.data_second == REFERENCE_ACCESS_MUTABLE))
                && let (Some(exp_inner), Some(act_inner)) = (
                    TypeId::new(expected_row.data_first),
                    TypeId::new(actual_row.data_first),
                )
                && ((self.is_generic_parameter_type(exp_inner)
                    && !self.is_rigid_active_generic_parameter(exp_inner))
                    || self.typed.type_pool.types_compatible(exp_inner, act_inner)
                    || (self.typed.type_pool.row(exp_inner).is_some_and(|er| {
                        self.typed.type_pool.row(act_inner).is_some_and(|ar| {
                            er.kind == TypeKind::Array
                                && ar.kind == TypeKind::Array
                                && self.typed.type_pool.array_extent(exp_inner)
                                    == self.typed.type_pool.array_extent(act_inner)
                                && TypeId::new(er.data_first).is_some_and(|ee| {
                                    TypeId::new(ar.data_first).is_some_and(|ae| {
                                        self.typed.type_pool.types_compatible(ee, ae)
                                    })
                                })
                        })
                    })))
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Array
                && actual_row.kind == TypeKind::Array
                && self.typed.type_pool.array_extent(expected)
                    == self.typed.type_pool.array_extent(actual)
                && let (Some(exp_elem), Some(act_elem)) = (
                    TypeId::new(expected_row.data_first),
                    TypeId::new(actual_row.data_first),
                )
                && self.typed.type_pool.types_compatible(exp_elem, act_elem)
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Reference
                && expected_row.data_second == REFERENCE_ACCESS_SHARED
                && actual_row.kind != TypeKind::Reference
                && let Some(exp_inner) = TypeId::new(expected_row.data_first)
                && (self.typed.type_pool.types_compatible(exp_inner, actual)
                    || (self.is_generic_parameter_type(exp_inner)
                        && !self.is_rigid_active_generic_parameter(exp_inner)))
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Machine
                && actual_row.kind == TypeKind::Machine
                && self.types_compatible_with_generic_expected(expected, actual, 0)
            {
                return Some(expected);
            }
            let is_empty_untyped_array = actual_row.kind == TypeKind::Array
                && self.typed.type_pool.array_extent(actual) == FixedArrayExtent::Literal(0)
                && TypeId::new(actual_row.data_first) == Some(TypeId::UNIT);
            if expected_row.kind == TypeKind::Array
                && is_empty_untyped_array
                && self.typed.type_pool.array_extent(expected) == FixedArrayExtent::Literal(0)
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Slice
                && actual_row.kind == TypeKind::Array
                && (is_empty_untyped_array
                    || expected_row.data_first == actual_row.data_first
                    || match (
                        TypeId::new(expected_row.data_first),
                        TypeId::new(actual_row.data_first),
                    ) {
                        (Some(exp_elem), Some(act_elem)) => {
                            self.types_compatible_for_conformance(exp_elem, act_elem, 0)
                                || match (
                                    self.typed.type_pool.row(exp_elem),
                                    self.typed.type_pool.row(act_elem),
                                ) {
                                    (Some(er), Some(ar)) => {
                                        matches!(
                                            er.kind,
                                            TypeKind::Data | TypeKind::GenericInstance
                                        ) && matches!(
                                            ar.kind,
                                            TypeKind::Data | TypeKind::GenericInstance
                                        ) && er.data_first == ar.data_first
                                    }
                                    _ => false,
                                }
                        }
                        _ => false,
                    })
            {
                if let Some(slot) = expression_slot {
                    self.typed.record_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::ArrayToSlice,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
        }

        // Fixed-array with const-parameter extent (e.g. `@[T; Count]`) accepts a concrete
        // fixed-array literal extent (e.g. `@[u8; 4]`) when element types are compatible;
        // and same-nominal generic data/sum types (e.g. `Vector<previous, previous_total>` ->
        // `Vector<N, Total>`) accept when reference access is compatible.
        let exp_peeled = self.typed.type_pool.peel_references(expected);
        let act_peeled = self.typed.type_pool.peel_references(actual);
        if exp_peeled != act_peeled
            && let (Some(exp_peeled_row), Some(act_peeled_row)) = (
                self.typed.type_pool.row(exp_peeled),
                self.typed.type_pool.row(act_peeled),
            )
        {
            if exp_peeled_row.kind == TypeKind::Array
                && act_peeled_row.kind == TypeKind::Array
                && (matches!(
                    self.typed.type_pool.array_extent(exp_peeled),
                    FixedArrayExtent::ConstParameter { .. } | FixedArrayExtent::Expression { .. }
                ) || matches!(
                    self.typed.type_pool.array_extent(act_peeled),
                    FixedArrayExtent::ConstParameter { .. } | FixedArrayExtent::Expression { .. }
                ))
                && let (Some(exp_elem), Some(act_elem)) = (
                    TypeId::new(exp_peeled_row.data_first),
                    TypeId::new(act_peeled_row.data_first),
                )
                && (self.typed.type_pool.types_compatible(exp_elem, act_elem)
                    || self.is_generic_parameter_type(exp_elem))
            {
                return Some(expected);
            }
            if matches!(
                exp_peeled_row.kind,
                TypeKind::Data | TypeKind::GenericInstance
            ) && matches!(
                act_peeled_row.kind,
                TypeKind::Data | TypeKind::GenericInstance
            ) && exp_peeled_row.data_first == act_peeled_row.data_first
            {
                let args_compatible = match (exp_peeled_row.kind, act_peeled_row.kind) {
                    (TypeKind::GenericInstance, TypeKind::GenericInstance) => {
                        if exp_peeled_row.data_third != act_peeled_row.data_third {
                            false
                        } else {
                            let exp_args = self.typed.type_pool.arguments_slice(
                                exp_peeled_row.data_second,
                                exp_peeled_row.data_third,
                            );
                            let act_args = self.typed.type_pool.arguments_slice(
                                act_peeled_row.data_second,
                                act_peeled_row.data_third,
                            );
                            let owner_sym = exp_peeled_row.data_first;
                            exp_args.iter().zip(act_args.iter()).enumerate().all(
                                |(idx, (&e_raw, &a_raw))| match (
                                    TypeId::new(e_raw),
                                    TypeId::new(a_raw),
                                ) {
                                    (Some(e), Some(a)) => {
                                        let is_const_param =
                                            self.generic_params.iter().any(|entry| {
                                                entry.owner_symbol == owner_sym
                                                    && entry.param_index == idx as u32
                                                    && entry.is_const
                                            });
                                        if is_const_param {
                                            return self.const_arguments_compatible(e, a);
                                        }
                                        let const_int_compat = matches!(
                                            (
                                                self.typed.type_pool.kind(e),
                                                self.typed.type_pool.kind(a),
                                            ),
                                            (Some(TypeKind::ConstInteger), Some(TypeKind::Int))
                                                | (
                                                    Some(TypeKind::Int),
                                                    Some(TypeKind::ConstInteger),
                                                )
                                        );
                                        e == a
                                            || const_int_compat
                                            || self.is_generic_parameter_type(e)
                                            || self.is_generic_parameter_type(a)
                                            || self.types_compatible_for_conformance(e, a, 0)
                                    }
                                    _ => false,
                                },
                            )
                        }
                    }
                    // Sum variant without explicit type args (e.g. `Choice::Empty`) against `Choice<T>`.
                    _ => true,
                };
                let ref_access_ok = match (
                    self.typed.type_pool.row(expected),
                    self.typed.type_pool.row(actual),
                ) {
                    (Some(er), Some(ar))
                        if er.kind == TypeKind::Reference && ar.kind == TypeKind::Reference =>
                    {
                        er.data_second == ar.data_second
                            || (er.data_second == REFERENCE_ACCESS_SHARED
                                && ar.data_second == REFERENCE_ACCESS_MUTABLE)
                    }
                    (Some(er), Some(ar)) => {
                        er.kind != TypeKind::Reference && ar.kind != TypeKind::Reference
                    }
                    _ => false,
                };
                if args_compatible && ref_access_ok {
                    return Some(expected);
                }
            }
        }

        if actual == TypeId::UNTYPED_INT && self.is_generic_parameter_type(expected) {
            return Some(expected);
        }

        // `@[mutable] T` -> `@[mutable] Accessor<T>` for `LayoutStorage` field projections
        // passed to `|layout|::read` / `|layout|::write` / `|layout|::swap`.
        if let (Some(er), Some(ar)) = (
            self.typed.type_pool.row(expected),
            self.typed.type_pool.row(actual),
        ) && er.kind == TypeKind::Reference
            && ar.kind == TypeKind::Reference
            && (er.data_second == ar.data_second
                || (er.data_second == REFERENCE_ACCESS_SHARED
                    && ar.data_second == REFERENCE_ACCESS_MUTABLE))
            && let (Some(exp_inner), Some(act_inner)) =
                (TypeId::new(er.data_first), TypeId::new(ar.data_first))
            && let Some(exp_inner_row) = self.typed.type_pool.row(exp_inner)
            && exp_inner_row.kind == TypeKind::GenericInstance
            && exp_inner_row.data_third == 1
            && self.resolved.intrinsic(exp_inner_row.data_first)
                == Some(IntrinsicDeclaration::Accessor)
            && let Some(&arg_raw) = self
                .typed
                .type_pool
                .arguments_slice(exp_inner_row.data_second, 1)
                .first()
            && let Some(accessor_elem) = TypeId::new(arg_raw)
            && self
                .typed
                .type_pool
                .types_compatible(accessor_elem, act_inner)
        {
            return Some(expected);
        }

        // `LayoutStorage<T, L>` initialized directly from a value of its underlying carrier `T`
        // (e.g. `mutable record: LayoutStorage<Envelope<...>, EnvelopeLayout<...>> = Envelope { .. }`).
        if let Some(exp_row) = self.typed.type_pool.row(expected)
            && exp_row.kind == TypeKind::GenericInstance
            && exp_row.data_third >= 1
            && self.resolved.intrinsic(exp_row.data_first)
                == Some(IntrinsicDeclaration::LayoutStorage)
            && let Some(&carrier_raw) = self
                .typed
                .type_pool
                .arguments_slice(exp_row.data_second, exp_row.data_third)
                .first()
            && let Some(carrier_ty) = TypeId::new(carrier_raw)
            && self.overload_argument_compatible(carrier_ty, actual, 0)
        {
            return Some(expected);
        }

        // Machine signature compatibility when arity, parameters, and return types match
        // (including dependent const-indexed generic return types like `Indexed<limit>`).
        if let (Some(exp_row), Some(act_row)) = (
            self.typed.type_pool.row(expected),
            self.typed.type_pool.row(actual),
        ) && exp_row.kind == TypeKind::Machine
            && act_row.kind == TypeKind::Machine
            && exp_row.data_second == act_row.data_second
            && let (Some(exp_ret), Some(act_ret)) = (
                TypeId::new(exp_row.data_third),
                TypeId::new(act_row.data_third),
            )
            && self.overload_argument_compatible(exp_ret, act_ret, 0)
        {
            let exp_params = self
                .typed
                .type_pool
                .arguments_slice(exp_row.data_first, exp_row.data_second);
            let act_params = self
                .typed
                .type_pool
                .arguments_slice(act_row.data_first, act_row.data_second);
            let params_match = exp_params.iter().zip(act_params.iter()).all(|(&e, &a)| {
                matches!(
                    (TypeId::new(e), TypeId::new(a)),
                    (Some(et), Some(at)) if self.overload_argument_compatible(et, at, 0)
                )
            });
            if params_match {
                return Some(expected);
            }
        }

        // Case-level / requires-level type equations (e.g. `requires Kind == u32 || Kind == u64`
        // or `data Owner<T> requires (self in Owner::Var) && T == Concrete`), also through matching references.
        let eq_direct = self.active_type_equations.iter().any(|&(gp, concrete)| {
            (gp == expected && self.overload_argument_compatible(concrete, actual, 0))
                || (gp == actual && self.overload_argument_compatible(expected, concrete, 0))
        });
        let eq_through_ref = if !eq_direct
            && let (Some(er), Some(ar)) = (
                self.typed.type_pool.row(expected),
                self.typed.type_pool.row(actual),
            )
            && er.kind == TypeKind::Reference
            && ar.kind == TypeKind::Reference
            && (er.data_second == ar.data_second
                || (er.data_second == REFERENCE_ACCESS_SHARED
                    && ar.data_second == REFERENCE_ACCESS_MUTABLE))
        {
            self.active_type_equations.iter().any(|&(gp, concrete)| {
                (gp == exp_peeled && self.overload_argument_compatible(concrete, act_peeled, 0))
                    || (gp == act_peeled
                        && self.overload_argument_compatible(exp_peeled, concrete, 0))
            })
        } else {
            false
        };
        if eq_direct || eq_through_ref {
            return Some(expected);
        }

        // Parameterized integer width `u<N>` / `i<N>` against a fixed-width integer of the same signedness.
        if let Some(signed) = self.is_generic_width_integer(expected)
            && let Some(act_row) = self.typed.type_pool.row(actual)
            && ((act_row.kind == TypeKind::Int && act_row.data_first == signed)
                || act_row.kind == TypeKind::UntypedInt)
        {
            return Some(expected);
        }
        if let Some(signed) = self.is_generic_width_integer(actual)
            && let Some(exp_row) = self.typed.type_pool.row(expected)
            && exp_row.kind == TypeKind::Int
            && exp_row.data_first == signed
        {
            return Some(expected);
        }

        let message = self.refusal_message(
            TypeRefusalKind::TypeMismatch,
            Some(expected),
            Some(actual),
            destination,
            Some(expression),
        );
        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            self.ast.expressions.source_span(expression),
            Some(expected),
            Some(actual),
            message,
        );
        None
    }

    /// Close the three const indices on the installed external binding types.
    /// An unused byte coordinate has zero width. The selected variant still
    /// undergoes ordinary field typing and the host checks the exact layout.
    fn infer_locator_literal(
        &mut self,
        owner: u32,
        case: &str,
        literal: &syntax_trees::expression::TableStructLiteral,
    ) -> Option<TypeId> {
        if !self
            .data_sources
            .get(owner)
            .is_some_and(|source| self.resolved.external_binding_sources.contains(source))
        {
            return None;
        }
        let name = self.data_names.get(owner).copied()?;
        let mut widths = [0; 3];
        let locator = match (name, case) {
            ("ForeignBinding", "Syscall") => None,
            ("ForeignBinding", "DllImport") => {
                let [field] = self.ast.expressions.struct_fields(literal.fields) else {
                    return None;
                };
                let ExpressionNode::StructLiteral(import) =
                    self.ast.expressions.expression(field.value)
                else {
                    return None;
                };
                Some(import)
            }
            ("DllImport" | "ForeignExport", _) => Some(literal),
            _ => return None,
        };
        if let Some(locator) = locator {
            for field in self.ast.expressions.struct_fields(locator.fields) {
                let index = match (name, field.name.as_str(self.ast)) {
                    ("ForeignExport", "export" | "symbol" | "name") => 0,
                    ("ForeignExport", "version") => 1,
                    ("ForeignExport", "section") => 2,
                    (_, "ordinal") => continue,
                    ("ForeignExport", _) => return None,
                    (_, "library" | "object" | "install_name" | "module") => 0,
                    (_, "export" | "symbol" | "name") => 1,
                    (_, "version") => 2,
                    _ => return None,
                };
                widths[index] = match self.ast.expressions.expression(field.value) {
                    ExpressionNode::String(bytes) => bytes.len() as u64,
                    ExpressionNode::ArrayLiteral(elements) => elements.len() as u64,
                    _ => return None,
                };
            }
        }
        let arguments = widths.map(|width| self.typed.type_pool.intern_const_u64(width).raw());
        Some(
            self.typed
                .type_pool
                .intern_generic_instance(owner, &arguments),
        )
    }

    fn type_expression(
        &mut self,
        handle: ExpressionHandle,
        expected_type: Option<TypeId>,
    ) -> Option<TypeId> {
        self.type_expression_in_context(handle, expected_type, Destination::Value)
    }

    fn type_expression_in_context(
        &mut self,
        handle: ExpressionHandle,
        expected_type: Option<TypeId>,
        destination: Destination,
    ) -> Option<TypeId> {
        if !handle.is_valid() {
            return None;
        }
        let span = self.ast.expressions.source_span(handle);
        let inferred_type = match self.ast.expressions.expression(handle) {
            ExpressionNode::Integer(literal) => {
                if let Some(landing) = literal.landing() {
                    let landed_type =
                        type_id_from_landed_integer(&mut self.typed.type_pool, landing.landed_type);
                    let admitted = match literal.decimal_value_i128() {
                        Some(value) => landing.landed_type.admits_i128(value),
                        None => literal
                            .value_bignum()
                            .is_some_and(|value| landing.landed_type.admits(&value)),
                    };
                    if !admitted {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            Some(landed_type),
                            None,
                            format!(
                                "integer literal `{}` is outside `{}`",
                                literal.canonical_spelling(),
                                landing.landed_type.name()
                            ),
                        );
                        None
                    } else {
                        Some(landed_type)
                    }
                } else {
                    Some(TypeId::UNTYPED_INT)
                }
            }
            ExpressionNode::Float(spelling) => {
                if let Some(format) = spelling.literal(self.ast).and_then(|lit| lit.landing()) {
                    Some(type_id_from_float_format(format))
                } else {
                    Some(TypeId::UNTYPED_FLOAT)
                }
            }
            ExpressionNode::UndeterminedNaN(format) => Some(type_id_from_float_format(*format)),
            ExpressionNode::Boolean(_) => Some(TypeId::BOOL),
            ExpressionNode::String(_) => {
                if let Some(expected) = expected_type
                    && self.is_shared_u8_slice(expected)
                {
                    Some(expected)
                } else {
                    Some(TypeId::STR)
                }
            }
            ExpressionNode::Name {
                members,
                application,
            } => {
                let resolved_symbol = self.resolved.expression_symbol(self.dense_index, handle);
                let idents = self.ast.expressions.identifier_path_members(*members);
                let name_text = idents.last().map_or("", |ident| ident.as_str(self.ast));
                // Handle applied member paths such as `Header::<'bytes>::window` where
                // `members` is `["Header"]` and `application.member` carries `"window"`.
                if let Some(app) = application
                    && app.member.is_valid()
                    && let Some(member_ident) = self
                        .ast
                        .expressions
                        .static_member(app.member)
                        .and_then(|member| member.selected_members(self.ast).last())
                    && let Some(symbol) = resolved_symbol
                    && let Some(signature) =
                        self.member_signature(symbol, member_ident.as_str(self.ast))
                {
                    return Some(signature);
                }
                if let Some(local_type) = self
                    .lookup_local(resolved_symbol, name_text)
                    .map(|entry| entry.type_id)
                {
                    Some(local_type)
                } else if let Some(symbol) = resolved_symbol {
                    if let Some(symbol_type) = self.symbol_type(symbol) {
                        Some(symbol_type)
                    } else if self.in_contract
                        && self.resolved.intrinsic(symbol.raw())
                            == Some(IntrinsicDeclaration::AddressBound)
                    {
                        // Like embed, the exclusive bound can exceed the executable carrier.
                        Some(TypeId::UNTYPED_INT)
                    } else if self.constant_depth > 0
                        && let Ok(index) = self
                            .inferred_constants
                            .binary_search_by_key(&symbol.raw(), |entry| entry.0.raw())
                    {
                        self.infer_constant(index)
                    } else if let Some(variant) = self.resolved_variant(handle) {
                        // Case values require a carrier. A bare name can be a value binder
                        // even when an unrelated sum declares a case with that spelling.
                        let variant = variant.owner_symbol;
                        let variant_owner_ty = expected_type
                            .filter(|&exp| {
                                self.typed.type_pool.row(exp).is_some_and(|row| {
                                    matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                                        && row.data_first == variant
                                })
                            })
                            .unwrap_or_else(|| self.typed.type_pool.intern_data(variant));
                        Some(variant_owner_ty)
                    } else if let Some((_, state_sig)) = self
                        .active_machine_states
                        .iter()
                        .rev()
                        .find(|(state_name, _)| *state_name == name_text)
                    {
                        Some(*state_sig)
                    } else if idents.len() >= 2
                        && let Some(signature) = self.member_signature(symbol, name_text)
                    {
                        Some(signature)
                    } else if let Some(active_param) = self
                        .active_generic_params
                        .iter()
                        .rev()
                        .find(|param| param.param_name == name_text)
                        .cloned()
                    {
                        if active_param.is_const {
                            Some(active_param.const_type.unwrap_or(TypeId::U64))
                        } else {
                            let canonical_sym = if let Some(existing) = self
                                .generic_params
                                .iter()
                                .find(|entry| {
                                    entry.owner_symbol == active_param.owner_symbol
                                        && entry.param_index == active_param.param_index
                                })
                                .and_then(|entry| entry.param_symbol)
                            {
                                existing.raw()
                            } else {
                                for entry in &mut self.generic_params {
                                    if entry.owner_symbol == active_param.owner_symbol
                                        && entry.param_index == active_param.param_index
                                        && entry.param_symbol.is_none()
                                    {
                                        entry.param_symbol = Some(symbol);
                                    }
                                }
                                symbol.raw()
                            };
                            Some(self.typed.type_pool.intern(
                                TypeKind::GenericParam,
                                canonical_sym,
                                active_param.param_index,
                                0,
                            ))
                        }
                    } else if matches!(
                        self.resolved.intrinsic(symbol.raw()),
                        Some(
                            IntrinsicDeclaration::Proposition
                                | IntrinsicDeclaration::Strict
                                | IntrinsicDeclaration::Identity
                                | IntrinsicDeclaration::TypeWitness
                        )
                    ) {
                        Some(TypeId::BOOL)
                    } else if matches!(
                        name_text,
                        "GlobalOrder" | "NoOrdering" | "ReceivePublish" | "Publish" | "Receive"
                    ) {
                        Some(TypeId::U32)
                    } else if is_target_namespace_entry_descriptor(
                        idents.first().map(|id| id.as_str(self.ast)),
                        idents.len(),
                    ) {
                        // Target-namespace entry-slot descriptor already validated by Stage 02
                        // (e.g. `linux_x86_64::ProgramEntry` in `Build::bind(...)`).
                        Some(self.typed.type_pool.intern_data(symbol.raw()))
                    } else if let Some(builtin_ty) =
                        builtin_type_from_name(&mut self.typed.type_pool, name_text)
                    {
                        Some(builtin_ty)
                    } else {
                        self.record_refusal(TypeRefusalKind::UnresolvedSymbol, span, None, None);
                        None
                    }
                } else if let Some((_, state_sig)) = self
                    .active_machine_states
                    .iter()
                    .rev()
                    .find(|(state_name, _)| *state_name == name_text)
                {
                    Some(*state_sig)
                } else if is_target_namespace_entry_descriptor(
                    idents.first().map(|id| id.as_str(self.ast)),
                    idents.len(),
                ) {
                    Some(TypeId::UNIT)
                } else if let Some(builtin_ty) =
                    builtin_type_from_name(&mut self.typed.type_pool, name_text)
                {
                    Some(builtin_ty)
                } else {
                    self.record_refusal(TypeRefusalKind::UnresolvedSymbol, span, None, None);
                    None
                }
            }
            ExpressionNode::Unary(unary) => {
                let operand_type = self.type_expression(unary.operand, None)?;
                match unary.operator {
                    UnaryOperator::LogicalNot => {
                        if operand_type == TypeId::BOOL || operand_type == TypeId::NEVER {
                            Some(TypeId::BOOL)
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                Some(TypeId::BOOL),
                                Some(operand_type),
                            );
                            None
                        }
                    }
                    UnaryOperator::BitwiseNot => {
                        if self.typed.type_pool.is_integer(operand_type)
                            || self.is_generic_parameter_type(operand_type)
                        {
                            Some(operand_type)
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            None
                        }
                    }
                    UnaryOperator::Dereference => {
                        let Some(row) = self.typed.type_pool.row(operand_type) else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            return None;
                        };
                        if row.kind == TypeKind::Reference {
                            TypeId::new(row.data_first)
                        } else {
                            self.record_refusal(
                                TypeRefusalKind::InvalidOperator,
                                span,
                                None,
                                Some(operand_type),
                            );
                            None
                        }
                    }
                }
            }
            ExpressionNode::Binary(binary) => {
                self.type_binary_expression(binary.left, binary.operator, binary.right, span)
            }
            ExpressionNode::Borrow(borrow) => {
                let expected_referent = expected_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .filter(|row| row.kind == TypeKind::Reference)
                    .and_then(|row| TypeId::new(row.data_first))
                    .filter(|referent| {
                        // Do not push `Accessor<T>` down into the borrowed place so both
                        // `@place` (`@T`) and `@accessor` (`@Accessor<T>`) are validated at
                        // the borrow boundary against `@Accessor<T>`.
                        !self.typed.type_pool.row(*referent).is_some_and(|row| {
                            row.kind == TypeKind::GenericInstance
                                && row.data_third == 1
                                && self.resolved.intrinsic(row.data_first)
                                    == Some(IntrinsicDeclaration::Accessor)
                        })
                    });
                let referent_type = self.type_expression(borrow.target, expected_referent)?;
                let access_tag = match borrow.access {
                    ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                    ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                        REFERENCE_ACCESS_MUTABLE
                    }
                };
                // Range slicing (`@records[..]`) already produces a slice reference;
                // apply the borrow's access mode to the slice instead of double-wrapping.
                if let ExpressionNode::Indexed(indexed) =
                    self.ast.expressions.expression(borrow.target)
                    && matches!(
                        self.ast.expressions.expression(indexed.index),
                        ExpressionNode::Range(_)
                    )
                    && let Some(row) = self.typed.type_pool.row(referent_type)
                    && row.kind == TypeKind::Reference
                    && let Some(inner_slice) = TypeId::new(row.data_first)
                {
                    Some(
                        self.typed
                            .type_pool
                            .intern_reference(inner_slice, access_tag),
                    )
                } else {
                    Some(
                        self.typed
                            .type_pool
                            .intern_reference(referent_type, access_tag),
                    )
                }
            }
            ExpressionNode::Cast(cast) => {
                let is_domain_entry_cast =
                    matches!(cast.form, language_core::cast_form::CastForm::Entry(_));
                let value_type = self.type_expression(
                    cast.value,
                    if is_domain_entry_cast {
                        expected_type
                    } else {
                        None
                    },
                );
                for &arg in self
                    .ast
                    .type_references
                    .type_reference_handles(cast.semantic_domain_arguments)
                {
                    let _ = self.lower_type_reference(arg, span);
                }
                let target_type = if is_domain_entry_cast {
                    value_type
                } else if cast.target_type.is_valid() {
                    let lowered = self.lower_type_reference(cast.target_type, span);
                    if let Some(recast_access) = cast.form.recast_access() {
                        let access_tag = match recast_access {
                            ReferenceAccess::Shared => REFERENCE_ACCESS_SHARED,
                            ReferenceAccess::Mutable | ReferenceAccess::WriteOnly => {
                                REFERENCE_ACCESS_MUTABLE
                            }
                        };
                        lowered.map(|ty| {
                            if self.typed.type_pool.kind(ty) == Some(TypeKind::Reference) {
                                ty
                            } else {
                                self.typed.type_pool.intern_reference(ty, access_tag)
                            }
                        })
                    } else {
                        lowered
                    }
                } else {
                    value_type
                };
                if target_type.is_none() {
                    self.record_refusal(TypeRefusalKind::InvalidCast, span, None, None);
                }
                target_type
            }
            ExpressionNode::Indexed(indexed) => {
                let collection_type = self.type_expression(indexed.collection, None)?;
                let reference_access = self
                    .typed
                    .type_pool
                    .row(collection_type)
                    .filter(|row| row.kind == TypeKind::Reference)
                    .map_or(REFERENCE_ACCESS_SHARED, |row| row.data_second);
                let carrier = self.typed.type_pool.peel_references(collection_type);
                let element_type = match self.typed.type_pool.row(carrier) {
                    Some(row) if matches!(row.kind, TypeKind::Array | TypeKind::Slice) => {
                        TypeId::new(row.data_first)
                    }
                    Some(row) if row.kind == TypeKind::Str => Some(TypeId::U8),
                    _ => {
                        self.record_refusal(
                            TypeRefusalKind::NotIndexable,
                            span,
                            None,
                            Some(collection_type),
                        );
                        None
                    }
                };
                if matches!(
                    self.ast.expressions.expression(indexed.index),
                    ExpressionNode::Range(_)
                ) {
                    let _ = self.type_expression(indexed.index, None);
                    element_type.map(|elem| {
                        let slice_type = self.typed.type_pool.intern_slice(elem);
                        self.typed
                            .type_pool
                            .intern_reference(slice_type, reference_access)
                    })
                } else {
                    if let Some(index_type) = self.type_expression(indexed.index, Some(TypeId::U64))
                        && !self.typed.type_pool.is_integer(index_type)
                        && !self.is_generic_parameter_type(index_type)
                        && index_type != TypeId::NEVER
                    {
                        self.record_refusal(
                            TypeRefusalKind::TypeMismatch,
                            self.ast.expressions.source_span(indexed.index),
                            Some(TypeId::U64),
                            Some(index_type),
                        );
                    }
                    element_type
                }
            }
            ExpressionNode::Member(member) => {
                let receiver_type = self.type_expression(member.receiver, None)?;
                let mut carrier = self.typed.type_pool.peel_references(receiver_type);
                // Unwrap transparent `LayoutStorage<T, Policy>` wrapper to its underlying carrier `T`.
                if let Some(row) = self.typed.type_pool.row(carrier)
                    && row.kind == TypeKind::GenericInstance
                    && row.data_third >= 1
                    && self.resolved.intrinsic(row.data_first)
                        == Some(IntrinsicDeclaration::LayoutStorage)
                    && let Some(&inner_raw) = self
                        .typed
                        .type_pool
                        .arguments_slice(row.data_second, row.data_third)
                        .first()
                    && let Some(inner_ty) = TypeId::new(inner_raw)
                {
                    carrier = self.typed.type_pool.peel_references(inner_ty);
                }
                let Some(carrier_row) = self.typed.type_pool.row(carrier) else {
                    self.record_refusal(
                        TypeRefusalKind::UnknownField,
                        span,
                        None,
                        Some(receiver_type),
                    );
                    return None;
                };
                if matches!(
                    carrier_row.kind,
                    TypeKind::Array | TypeKind::Slice | TypeKind::Str
                ) && member.case_variant.is_none()
                    && member.position.is_none()
                    && matches!(
                        member.member.as_str(self.ast),
                        "length" | "len" | "capacity"
                    )
                {
                    return Some(TypeId::U64);
                }
                let owner_symbol = match carrier_row.kind {
                    TypeKind::Data | TypeKind::GenericInstance => carrier_row.data_first,
                    _ => {
                        self.record_refusal(
                            TypeRefusalKind::UnknownField,
                            span,
                            None,
                            Some(receiver_type),
                        );
                        return None;
                    }
                };
                let selected_variant = if let Some(variant) = &member.case_variant {
                    Some((owner_symbol, variant.as_str(self.ast)))
                } else if let ExpressionNode::SavedSubject(saved) =
                    self.ast.expressions.expression(member.receiver)
                    && saved.pattern_head.is_valid()
                {
                    self.pattern_variant(saved.pattern_head)
                } else {
                    None
                };
                let field_lookup = if let Some((owner, name)) = selected_variant {
                    let member_name = member.member.as_str(self.ast);
                    self.lookup_variant_by_owner_and_name(owner, name)
                        .filter(|_| owner == owner_symbol)
                        .and_then(|variant| {
                            variant.fields.iter().find(|pf| {
                                if let Some(pos) = member.position {
                                    pf.field_index == pos
                                } else {
                                    pf.field_name == member_name
                                }
                            })
                        })
                        .map(|pf| (pf.field_index, pf.field_type))
                } else if let Some(origin) = &member.qualifier {
                    self.operation_field(
                        owner_symbol,
                        member.member.as_str(self.ast),
                        Some(origin.as_str(self.ast)),
                    )
                    .map(|signature| (0, signature))
                } else if let Some(position) = member.position {
                    self.lookup_data_field_by_position(owner_symbol, position)
                        .or_else(|| {
                            self.data_variants
                                .iter()
                                .filter(|variant| variant.owner_symbol == owner_symbol)
                                .find_map(|variant| {
                                    variant
                                        .fields
                                        .iter()
                                        .find(|pf| pf.field_index == position)
                                        .map(|pf| (pf.field_index, pf.field_type))
                                })
                        })
                } else {
                    let member_name = member.member.as_str(self.ast);
                    self.lookup_data_field_by_name(owner_symbol, member_name)
                        .or_else(|| {
                            self.active_match_variants
                                .iter()
                                .rev()
                                .find(|(sym, _)| *sym == owner_symbol)
                                .and_then(|(_, var_name)| {
                                    self.lookup_variant_by_owner_and_name(owner_symbol, var_name)
                                })
                                .and_then(|variant| {
                                    variant
                                        .fields
                                        .iter()
                                        .find(|pf| pf.field_name == member_name)
                                        .map(|pf| (pf.field_index, pf.field_type))
                                })
                        })
                        .or_else(|| {
                            self.data_variants
                                .iter()
                                .filter(|variant| variant.owner_symbol == owner_symbol)
                                .find_map(|variant| {
                                    variant
                                        .fields
                                        .iter()
                                        .find(|pf| pf.field_name == member_name)
                                        .map(|pf| (pf.field_index, pf.field_type))
                                })
                        })
                        .or_else(|| {
                            self.operation_field(owner_symbol, member_name, None)
                                .map(|signature| (0u32, signature))
                        })
                };
                let Some((field_index, raw_field_type)) = field_lookup else {
                    self.record_refusal(
                        TypeRefusalKind::UnknownField,
                        span,
                        None,
                        Some(receiver_type),
                    );
                    return None;
                };
                let field_type = if carrier_row.kind == TypeKind::GenericInstance {
                    let type_args = self
                        .typed
                        .type_pool
                        .arguments_slice(carrier_row.data_second, carrier_row.data_third)
                        .to_vec();
                    let bindings =
                        generic_bindings_for_owner(&self.generic_params, owner_symbol, &type_args);
                    substitute_type(&mut self.typed.type_pool, raw_field_type, &bindings)
                } else {
                    raw_field_type
                };
                if let Some(expression_slot) = self.dense_index.expression_slot(handle) {
                    self.typed.record_member_field(expression_slot, field_index);
                }
                if carrier_row.kind == TypeKind::GenericInstance {
                    self.typed.record_field_application(FieldApplicationEntry {
                        receiver_type: carrier,
                        field_symbol: field_index,
                        field_type,
                    });
                }
                Some(field_type)
            }
            ExpressionNode::Call(call) => {
                self.type_call_expression(handle, call, span, expected_type)
            }
            ExpressionNode::StructLiteral(struct_literal) => {
                let constructor = self.resolved.expression_symbol(self.dense_index, handle);
                let variant = self
                    .resolved_variant(handle)
                    .map(|entry| (entry.owner_symbol, entry.variant_name));
                let variant_name = variant.as_ref().map(|(_, name)| *name);
                let variant_owner_symbol = variant.as_ref().map(|(owner, _)| *owner);

                let nominal_type = if struct_literal.application_type.is_valid() {
                    self.lower_type_reference(struct_literal.application_type, span)
                } else if let Some(owner_sym) = variant_owner_symbol {
                    expected_type
                        .and_then(|exp| {
                            let candidate =
                                self.unwrap_layout_storage_value_type(exp).unwrap_or(exp);
                            self.typed
                                .type_pool
                                .row(candidate)
                                .is_some_and(|row| {
                                    matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                                        && row.data_first == owner_sym
                                })
                                .then_some(candidate)
                        })
                        .or_else(|| {
                            self.infer_locator_literal(owner_sym, variant_name?, struct_literal)
                        })
                        .or_else(|| Some(self.typed.type_pool.intern_data(owner_sym)))
                } else if let Some(symbol) = constructor {
                    expected_type
                        .and_then(|exp| {
                            let candidate =
                                self.unwrap_layout_storage_value_type(exp).unwrap_or(exp);
                            self.typed
                                .type_pool
                                .row(candidate)
                                .is_some_and(|row| {
                                    row.kind == TypeKind::GenericInstance
                                        && row.data_first == symbol.raw()
                                })
                                .then_some(candidate)
                        })
                        .or_else(|| self.symbol_type(symbol))
                        .or_else(|| Some(self.typed.type_pool.intern_data(symbol.raw())))
                } else {
                    None
                };

                let (owner_symbol, mut bindings) = nominal_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .map(|row| match row.kind {
                        TypeKind::Data => (Some(row.data_first), Vec::new()),
                        TypeKind::GenericInstance => {
                            let type_args = self
                                .typed
                                .type_pool
                                .arguments_slice(row.data_second, row.data_third)
                                .to_vec();
                            let bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                row.data_first,
                                &type_args,
                            );
                            (Some(row.data_first), bindings)
                        }
                        _ => (None, Vec::new()),
                    })
                    .unwrap_or((None, Vec::new()));

                for field in self.ast.expressions.struct_fields(struct_literal.fields) {
                    let field_name = field.name.as_str(self.ast);
                    let raw_expected_field_type = owner_symbol.and_then(|owner| {
                        if let Some(origin) = &field.qualifier {
                            return self.operation_field(
                                owner,
                                field_name,
                                Some(origin.as_str(self.ast)),
                            );
                        }
                        if let Some(var_name) = variant_name
                            && let Some(variant) =
                                self.lookup_variant_by_owner_and_name(owner, var_name)
                        {
                            return variant
                                .fields
                                .iter()
                                .find(|pf| pf.field_name == field_name)
                                .map(|pf| pf.field_type);
                        }
                        self.lookup_data_field_by_name(owner, field_name)
                            .map(|(_, field_type)| field_type)
                            .or_else(|| self.operation_field(owner, field_name, None))
                    });
                    let expected_field_type = raw_expected_field_type
                        .map(|ty| substitute_type(&mut self.typed.type_pool, ty, &bindings));
                    if owner_symbol.is_some() && expected_field_type.is_none() {
                        self.record_refusal(
                            TypeRefusalKind::UnknownField,
                            field.name.source_span(),
                            nominal_type,
                            None,
                        );
                    }
                    if let Some(exp_ty) = expected_field_type
                        && let Some(exp_row) = self.typed.type_pool.row(exp_ty)
                        && exp_row.kind == TypeKind::GenericParam
                        && owner_symbol.is_some_and(|owner| {
                            self.generic_params.iter().any(|gp| {
                                gp.owner_symbol == owner
                                    && gp.param_symbol.map(SymbolId::raw)
                                        == Some(exp_row.data_first)
                            })
                        })
                    {
                        if let Some(actual_ty) = self.type_expression(field.value, None) {
                            bindings.push((exp_row.data_first, actual_ty));
                        }
                    } else if let Some(exp_ty) = expected_field_type
                        && let Some(exp_row) = self.typed.type_pool.row(exp_ty)
                        && exp_row.kind == TypeKind::GenericInstance
                        && self.resolved.intrinsic(exp_row.data_first)
                            == Some(IntrinsicDeclaration::TypeWitness)
                    {
                        if let Some(actual_ty) = self.type_expression(field.value, None)
                            && let Some(owner) = owner_symbol
                            && let Some(witness_sym) = self.generic_params.iter().find_map(|gp| {
                                (gp.owner_symbol == owner && gp.param_name == field_name)
                                    .then_some(gp.param_symbol)
                                    .flatten()
                            })
                        {
                            bindings.push((witness_sym.raw(), actual_ty));
                        }
                    } else {
                        let _ = self.type_at_destination(
                            field.value,
                            expected_field_type,
                            Destination::Field {
                                owner: owner_symbol,
                                declared: raw_expected_field_type,
                            },
                        );
                    }
                }
                nominal_type
            }
            ExpressionNode::ArrayLiteral(elements) => {
                let element_handles = self.ast.expressions.expression_handles(*elements);
                let expected_element = expected_type
                    .and_then(|ty| self.typed.type_pool.row(ty))
                    .filter(|row| matches!(row.kind, TypeKind::Array | TypeKind::Slice))
                    .and_then(|row| TypeId::new(row.data_first));
                let mut unified_element = expected_element;
                for &element_handle in element_handles {
                    if let Some(element_type) = self.type_at_destination(
                        element_handle,
                        unified_element,
                        Destination::ArrayElement,
                    ) {
                        unified_element = match unified_element {
                            None => Some(element_type),
                            Some(current) => {
                                self.typed.type_pool.unify_types(current, element_type)
                            }
                        };
                    }
                }
                let final_element = unified_element.unwrap_or(TypeId::UNIT);
                self.typed.type_pool.intern_array(
                    final_element,
                    FixedArrayExtent::Literal(element_handles.len() as u64),
                )
            }
            ExpressionNode::Block(block) => {
                let saved_scope_depth = self.local_bindings.len();
                let stmts = self.ast.statements.block_statements(block.statements);
                for &statement_handle in stmts {
                    self.type_statement(statement_handle, expected_type.unwrap_or(TypeId::UNIT));
                }
                let result = if block.tail.is_valid() {
                    self.type_at_destination(block.tail, expected_type, destination)
                } else if stmts.last().is_some_and(|&last| {
                    matches!(
                        self.ast.statements.statement(last),
                        StatementNode::Transition(_) | StatementNode::Dispatch(_)
                    )
                }) {
                    Some(TypeId::NEVER)
                } else {
                    Some(TypeId::UNIT)
                };
                self.local_bindings.truncate(saved_scope_depth);
                result
            }
            ExpressionNode::Match(match_expression) => {
                let mut subject_types = Vec::new();
                for &capture_handle in self.ast.expressions.match_captures(*match_expression) {
                    let subject = self.ast.expressions.match_subject(capture_handle).subject;
                    subject_types.push(self.type_expression(subject, None));
                }
                let mut unified_result = expected_type;
                // A case equation may justify an arm locally without constraining
                // the next arm. Keep the first concrete witness for diagnostics only.
                let mut arm_witness = None;
                // A leading uninhabited arm cannot choose the expected type for
                // its peers. Keep its declared type until the join is known.
                let mut deferred_arms = Vec::new();
                for arm in self.ast.expressions.match_arms(match_expression.arms) {
                    let saved_scope_depth = self.local_bindings.len();
                    let saved_equations = self.active_type_equations.len();
                    let saved_variants = self.active_match_variants.len();
                    for (slot_index, &pattern) in self
                        .ast
                        .expressions
                        .match_patterns(arm.patterns)
                        .iter()
                        .enumerate()
                    {
                        let subject_type = subject_types.get(slot_index).copied().flatten();
                        self.type_match_pattern(pattern, subject_type);
                    }
                    if arm.guard.is_valid() {
                        self.check_bool_condition(arm.guard);
                    }
                    let destination = Destination::Arm(arm_witness);
                    if let Some(arm_type) =
                        self.type_at_destination(arm.value, unified_result, destination)
                    {
                        if unified_result.is_none() && self.is_never_type(arm_type) {
                            deferred_arms.push((arm.value, arm_type));
                        } else {
                            if let Some(common) = unified_result {
                                let witness = self.active_type_equations[saved_equations..]
                                    .iter()
                                    .find_map(|&(parameter, concrete)| {
                                        (parameter == common).then_some(concrete)
                                    });
                                if arm_witness.is_none() {
                                    arm_witness = witness;
                                }
                            }
                            unified_result = match unified_result {
                                None => Some(arm_type),
                                Some(current) => {
                                    self.typed.type_pool.unify_types(current, arm_type)
                                }
                            };
                        }
                    }
                    self.active_match_variants.truncate(saved_variants);
                    self.active_type_equations.truncate(saved_equations);
                    self.local_bindings.truncate(saved_scope_depth);
                }
                if let Some(result) = unified_result {
                    for (expression, actual) in deferred_arms {
                        self.apply_expected_type(expression, result, actual);
                    }
                    Some(result)
                } else {
                    deferred_arms.first().map(|&(_, actual)| actual)
                }
            }
            ExpressionNode::Range(range) => {
                let start_type = self.type_expression_with_expected(range.start, expected_type);
                let end_type = self.type_expression_with_expected(
                    range.end,
                    expected_type
                        .or(start_type)
                        .filter(|&t| t != TypeId::UNTYPED_INT),
                );
                start_type
                    .filter(|&t| t != TypeId::UNTYPED_INT)
                    .or(end_type)
                    .or(expected_type)
                    .or(Some(TypeId::U64))
            }
            ExpressionNode::Membership(membership) => {
                let value_type = self.type_expression(membership.value, None);
                for &arg in self
                    .ast
                    .type_references
                    .type_reference_handles(membership.domain_arguments)
                {
                    let _ = self.lower_type_reference(arg, span);
                }
                if let (Some(actual_ty), Some(domain_sym)) = (
                    value_type,
                    self.resolved.expression_symbol(self.dense_index, handle),
                ) && let Some(&expected_carrier) =
                    self.domain_carrier_types.get(domain_sym.raw())
                {
                    let actual_carrier = self.typed.type_pool.peel_references(actual_ty);
                    if !self.is_generic_parameter_type(actual_carrier)
                        && self
                            .typed
                            .type_pool
                            .unify_types(expected_carrier, actual_carrier)
                            .is_none()
                    {
                        let value_span = self.ast.expressions.source_span(membership.value);
                        let message = self.refusal_message(
                            TypeRefusalKind::TypeMismatch,
                            Some(expected_carrier),
                            Some(actual_ty),
                            refusals::Destination::DomainMembership,
                            Some(membership.value),
                        );
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            value_span,
                            Some(expected_carrier),
                            Some(actual_ty),
                            message,
                        );
                    }
                }
                Some(TypeId::BOOL)
            }
            ExpressionNode::ZeroValue(type_ref) | ExpressionNode::TypeExpression(type_ref) => {
                self.lower_type_reference(*type_ref, span)
            }
            ExpressionNode::SavedSubject(saved) => {
                let subject = self.ast.expressions.match_subject(saved.capture).subject;
                self.dense_index
                    .expression_slot(subject)
                    .and_then(|slot| self.typed.expression_type(slot))
            }
            ExpressionNode::Atomic(atomic) => {
                let _ = self.type_expression(atomic.value, None);
                self.type_expression(atomic.result, expected_type)
            }
            ExpressionNode::RequirementBinding(binding) => {
                if binding.machine.is_valid() {
                    self.type_expression(binding.machine, None)
                } else {
                    let owner = self.resolved.expression_symbol(self.dense_index, handle)?;
                    let req_name = binding.requirement.as_str(self.ast).to_owned();
                    let mut raw_args = Vec::new();
                    for &arg_handle in self
                        .ast
                        .type_references
                        .type_reference_handles(binding.trait_arguments)
                    {
                        if let Some(ty) = self.lower_type_reference(arg_handle, span) {
                            raw_args.push(ty.raw());
                        }
                    }
                    self.lookup_trait_method_by_symbol(owner.raw(), &req_name)
                        .map(|method| (method.id.trait_symbol, method.signature_type))
                        .map(|(trait_sym, sig)| {
                            if raw_args.is_empty() {
                                sig
                            } else {
                                let bindings = generic_bindings_for_owner(
                                    &self.generic_params,
                                    trait_sym,
                                    &raw_args,
                                );
                                substitute_type(&mut self.typed.type_pool, sig, &bindings)
                            }
                        })
                }
            }
        };

        if let Some(type_id) = inferred_type {
            if let Some(slot) = self.dense_index.expression_slot(handle) {
                let _ = self.typed.bind_expression_type(slot, type_id);
            }
            self.typed.metrics.typed_expressions =
                self.typed.metrics.typed_expressions.saturating_add(1);
        }
        inferred_type
    }

    /// A static value must match its instantiated carrier even if the body never reads it.
    fn check_const_trait_arguments(
        &mut self,
        owner: u32,
        static_args: &[StaticMachineArgument],
        call_bindings: &[(u32, TypeId)],
        span: SourceSpan,
    ) {
        let const_entries: Vec<(u32, Option<TypeId>)> = self
            .generic_params
            .iter()
            .filter(|entry| entry.owner_symbol == owner && entry.is_const)
            .map(|entry| (entry.param_index, entry.const_type))
            .collect();
        if const_entries.is_empty() {
            return;
        }
        let total_entries = self
            .generic_params
            .iter()
            .filter(|entry| entry.owner_symbol == owner)
            .count();
        let align_const =
            static_args.len() < total_entries && static_args.len() == const_entries.len();
        let mut effective_call_bindings = call_bindings.to_vec();
        for (const_idx, &(param_index, _)) in const_entries.iter().enumerate() {
            let Some(param_symbol) = self
                .generic_params
                .iter()
                .find(|entry| entry.owner_symbol == owner && entry.param_index == param_index)
                .and_then(|entry| entry.param_symbol)
            else {
                continue;
            };
            if effective_call_bindings
                .iter()
                .any(|&(bound_symbol, _)| bound_symbol == param_symbol.raw())
            {
                continue;
            }
            let arg_pos = if align_const {
                const_idx
            } else {
                param_index as usize
            };
            let Some(argument) = static_args.get(arg_pos) else {
                continue;
            };
            let Some(supplied) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
            else {
                continue;
            };
            if self.resolved.conformance_trait(supplied).is_none() {
                continue;
            }
            let lowered_conf_args = self
                .lower_conformance_application_arguments(supplied, argument, span)
                .unwrap_or_default();
            let supplied_type = if lowered_conf_args.is_empty() {
                self.typed.type_pool.intern_data(supplied.raw())
            } else {
                self.typed
                    .type_pool
                    .intern_generic_instance(supplied.raw(), &lowered_conf_args)
            };
            effective_call_bindings.push((param_symbol.raw(), supplied_type));
        }
        for (const_idx, (param_index, const_ty_opt)) in const_entries.into_iter().enumerate() {
            let Some(const_ty) = const_ty_opt else {
                continue;
            };
            let Some(trait_row) = self.typed.type_pool.row(const_ty) else {
                continue;
            };
            if !matches!(trait_row.kind, TypeKind::Data | TypeKind::GenericInstance) {
                continue;
            }
            let required_trait_raw = trait_row.data_first;
            let Some(required_trait) = SymbolId::new(required_trait_raw) else {
                continue;
            };
            let Some(required_name) = self
                .trait_schemas
                .iter()
                .find(|schema| schema.symbol_id == required_trait_raw)
                .map(|schema| schema.name.clone())
            else {
                continue;
            };
            let arg_pos = if align_const {
                const_idx
            } else {
                param_index as usize
            };
            let Some(argument) = static_args.get(arg_pos) else {
                continue;
            };
            let Some(supplied) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
            else {
                continue;
            };
            let Some(implemented) = self.resolved.conformance_trait(supplied) else {
                continue;
            };
            let arg_span = argument
                .selected_members(self.ast)
                .last()
                .map(|ident| ident.source_span())
                .unwrap_or(span);
            let supplied_leaf = argument
                .selected_members(self.ast)
                .last()
                .map(|ident| ident.as_str(self.ast))
                .unwrap_or("");
            let inherits_required = self.trait_inherits_or_equals(implemented, required_trait);
            let refined_parent = if inherits_required {
                None
            } else {
                self.trait_schemas
                    .iter()
                    .find(|candidate| {
                        candidate.symbol_id == required_trait_raw && candidate.is_refinement
                    })
                    .and_then(|candidate| {
                        candidate
                            .parent_traits
                            .iter()
                            .copied()
                            .find(|&parent| self.trait_inherits_or_equals(implemented, parent))
                    })
            };
            if !inherits_required && refined_parent.is_none() {
                let implemented_name = self
                    .trait_schemas
                    .iter()
                    .find(|schema| schema.symbol_id == implemented.raw())
                    .map_or("", |schema| schema.name.as_str());
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    arg_span,
                    None,
                    None,
                    format!(
                        "`{supplied_leaf}` implements `{implemented_name}`, which neither is nor inherits `{required_name}`"
                    ),
                );
                continue;
            }
            self.check_operational_refinements(supplied, required_trait, arg_span);
            if trait_row.kind == TypeKind::GenericInstance {
                let required_args: Vec<TypeId> = self
                    .typed
                    .type_pool
                    .arguments_slice(trait_row.data_second, trait_row.data_third)
                    .to_vec()
                    .into_iter()
                    .filter_map(TypeId::new)
                    .map(|arg| {
                        substitute_type(&mut self.typed.type_pool, arg, &effective_call_bindings)
                    })
                    .collect();
                let mut supplied_args = self
                    .conformance_keys
                    .iter()
                    .find(|key| key.alias_symbol == Some(supplied))
                    .map(|key| key.argument_types.clone());
                if let Some(actual_args) = supplied_args.as_mut()
                    && let Some(conf_arg_raws) =
                        self.lower_conformance_application_arguments(supplied, argument, span)
                    && !conf_arg_raws.is_empty()
                {
                    let conf_bindings = generic_bindings_for_owner(
                        &self.generic_params,
                        supplied.raw(),
                        &conf_arg_raws,
                    );
                    if !conf_bindings.is_empty() {
                        for supplied_arg in actual_args.iter_mut() {
                            *supplied_arg = substitute_type(
                                &mut self.typed.type_pool,
                                *supplied_arg,
                                &conf_bindings,
                            );
                        }
                    }
                }
                let matches = if let Some(actual_args) = supplied_args.as_deref() {
                    if inherits_required {
                        self.project_trait_arguments(implemented, actual_args, required_trait)
                            .is_some_and(|projected_supplied| {
                                self.trait_arguments_match(
                                    required_trait,
                                    &required_args,
                                    &projected_supplied,
                                )
                            })
                    } else if let Some(common_parent) = refined_parent {
                        match (
                            self.project_trait_arguments(
                                required_trait,
                                &required_args,
                                common_parent,
                            ),
                            self.project_trait_arguments(implemented, actual_args, common_parent),
                        ) {
                            (Some(projected_required), Some(projected_supplied)) => self
                                .trait_arguments_match(
                                    common_parent,
                                    &projected_required,
                                    &projected_supplied,
                                ),
                            _ => false,
                        }
                    } else {
                        false
                    }
                } else {
                    false
                };
                if !matches {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        arg_span,
                        None,
                        None,
                        format!(
                            "`{supplied_leaf}` does not satisfy `{required_name}` with the required type arguments"
                        ),
                    );
                }
            }
        }
    }

    fn lower_conformance_application_arguments(
        &mut self,
        conformance_symbol: SymbolId,
        argument: &StaticMachineArgument,
        span: SourceSpan,
    ) -> Option<Vec<u32>> {
        if argument.type_reference.is_valid() {
            match self
                .ast
                .type_references
                .type_reference(argument.type_reference)
            {
                TypeReferenceNode::Generic { arguments, .. } => {
                    let arg_handles = self
                        .ast
                        .type_references
                        .type_reference_handles(*arguments)
                        .to_vec();
                    let mut lowered_arguments = Vec::with_capacity(arg_handles.len());
                    for arg_handle in arg_handles {
                        self.type_argument_depth += 1;
                        let lowered = self.lower_type_reference(arg_handle, span);
                        self.type_argument_depth -= 1;
                        lowered_arguments.push(lowered?.raw());
                    }
                    return Some(lowered_arguments);
                }
                TypeReferenceNode::StaticSelection(inner)
                | TypeReferenceNode::ConstructorCarrier(inner) => {
                    let inner = inner.clone();
                    return self.lower_conformance_application_arguments(
                        conformance_symbol,
                        &inner,
                        span,
                    );
                }
                _ => {}
            }
        }
        let Some(application) = &argument.application else {
            return Some(Vec::new());
        };
        if application.arguments.is_empty() {
            return Some(Vec::new());
        }
        let mut lowered_arguments = Vec::with_capacity(application.arguments.len());
        for (argument_index, nested_argument) in application.arguments.iter().enumerate() {
            let expected_const_type = self
                .generic_params
                .iter()
                .find(|entry| {
                    entry.owner_symbol == conformance_symbol.raw()
                        && entry.param_index == argument_index as u32
                        && entry.is_const
                })
                .and_then(|entry| entry.const_type);
            self.type_argument_depth += 1;
            let lowered = self.lower_static_machine_argument_with_expected(
                nested_argument,
                expected_const_type,
                span,
            );
            self.type_argument_depth -= 1;
            lowered_arguments.push(lowered?.raw());
        }
        Some(lowered_arguments)
    }

    fn project_trait_arguments(
        &mut self,
        from_trait: SymbolId,
        from_arguments: &[TypeId],
        target_trait: SymbolId,
    ) -> Option<Vec<TypeId>> {
        if from_trait == target_trait {
            return Some(from_arguments.to_vec());
        }
        let mut pending = vec![(from_trait, from_arguments.to_vec())];
        let mut seen = Vec::new();
        while let Some((current_trait, current_arguments)) = pending.pop() {
            if seen.contains(&current_trait) {
                continue;
            }
            if seen.len() >= self.trait_schemas.len() {
                return None;
            }
            seen.push(current_trait);
            let Some(schema) = self.find_trait_schema(current_trait.raw()) else {
                continue;
            };
            let mut parent_applications = schema.parent_applications.clone();
            if let Some(refined_application) = schema.refined_application {
                parent_applications.push(refined_application);
            }
            let current_raw: Vec<u32> = current_arguments.iter().map(|ty| ty.raw()).collect();
            let bindings =
                generic_bindings_for_owner(&self.generic_params, current_trait.raw(), &current_raw);
            for parent_application in parent_applications {
                let instantiated =
                    substitute_type(&mut self.typed.type_pool, parent_application, &bindings);
                let Some(row) = self.typed.type_pool.row(instantiated) else {
                    continue;
                };
                let (parent_symbol, parent_arguments) = match row.kind {
                    TypeKind::Data => {
                        let Some(symbol) = SymbolId::new(row.data_first) else {
                            continue;
                        };
                        (symbol, Vec::new())
                    }
                    TypeKind::GenericInstance => {
                        let Some(symbol) = SymbolId::new(row.data_first) else {
                            continue;
                        };
                        let arguments = self
                            .typed
                            .type_pool
                            .arguments_slice(row.data_second, row.data_third)
                            .iter()
                            .copied()
                            .filter_map(TypeId::new)
                            .collect();
                        (symbol, arguments)
                    }
                    _ => continue,
                };
                if parent_symbol == target_trait {
                    return Some(parent_arguments);
                }
                pending.push((parent_symbol, parent_arguments));
            }
        }
        None
    }

    fn trait_arguments_match(
        &self,
        trait_symbol: SymbolId,
        required_arguments: &[TypeId],
        supplied_arguments: &[TypeId],
    ) -> bool {
        supplied_arguments.len() == required_arguments.len()
            && supplied_arguments
                .iter()
                .zip(required_arguments.iter())
                .enumerate()
                .all(|(argument_index, (&supplied_arg, &required_arg))| {
                    let is_const_param = self.generic_params.iter().any(|entry| {
                        entry.owner_symbol == trait_symbol.raw()
                            && entry.param_index == argument_index as u32
                            && entry.is_const
                    });
                    if is_const_param {
                        self.const_arguments_compatible(required_arg, supplied_arg)
                    } else {
                        self.types_compatible_for_conformance(required_arg, supplied_arg, 0)
                    }
                })
    }

    fn check_boolean_arguments(
        &mut self,
        owner: u32,
        arguments: &[StaticMachineArgument],
        bindings: &[(u32, TypeId)],
        span: SourceSpan,
    ) {
        for (ordinal, argument) in arguments.iter().enumerate() {
            let Some(parameter) = self.generic_params.iter().find(|parameter| {
                parameter.owner_symbol == owner && parameter.param_index == ordinal as u32
            }) else {
                continue;
            };
            let expected = parameter
                .const_type
                .map(|carrier| substitute_type(&mut self.typed.type_pool, carrier, bindings));
            if argument.type_reference.is_valid()
                && let TypeReferenceNode::ConstExpression(expression) = self
                    .ast
                    .type_references
                    .type_reference(argument.type_reference)
                && matches!(
                    self.ast.expressions.expression(*expression),
                    ExpressionNode::Boolean(_)
                )
            {
                if !parameter.is_const
                    || expected.is_some_and(|carrier| {
                        !self.types_compatible_with_generic_expected(carrier, TypeId::BOOL, 0)
                    })
                {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        self.ast.expressions.source_span(*expression),
                        expected,
                        Some(TypeId::BOOL),
                    );
                }
            } else if expected == Some(TypeId::BOOL)
                && (argument.const_literal.is_some()
                    || matches!(argument.path.as_ref(), [name] if builtin_type_from_name(&mut self.typed.type_pool, name.as_str(self.ast)).is_some()))
            {
                self.record_refusal(TypeRefusalKind::TypeMismatch, span, expected, None);
            }
        }
    }

    fn lower_explicit_call_type_arguments(
        &mut self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
        generic_owner: Option<u32>,
        span: SourceSpan,
    ) -> Vec<u32> {
        let expected_const_for =
            |params: &[GenericParamEntry], arg_index: usize| -> Option<TypeId> {
                let owner = generic_owner?;
                params
                    .iter()
                    .find(|entry| {
                        entry.owner_symbol == owner
                            && entry.param_index == arg_index as u32
                            && entry.is_const
                    })
                    .and_then(|entry| entry.const_type)
            };
        let arguments = if call.machine_arguments.is_empty()
            && call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(app),
                ..
            } = self.ast.expressions.expression(call.callee)
        {
            &app.arguments[..]
        } else {
            &call.machine_arguments[..]
        };
        let mut explicit_args = Vec::with_capacity(arguments.len());
        for (ordinal, argument) in arguments.iter().enumerate() {
            let expected_const = expected_const_for(&self.generic_params, ordinal);
            if let Some(argument_type) =
                self.lower_static_machine_argument_with_expected(argument, expected_const, span)
            {
                if !argument.type_reference.is_valid()
                    && argument.application.is_some()
                    && self.typed.type_pool.kind(argument_type) == Some(TypeKind::GenericInstance)
                    && let Some(slot) = self.dense_index.expression_slot(handle)
                {
                    self.typed
                        .record_applied_call_argument(slot, ordinal as u32, argument_type);
                }
                explicit_args.push(argument_type.raw());
            }
        }
        explicit_args
    }

    fn lower_static_machine_argument(
        &mut self,
        argument: &StaticMachineArgument,
        span: SourceSpan,
    ) -> Option<TypeId> {
        self.lower_static_machine_argument_with_expected(argument, None, span)
    }

    fn lower_static_machine_argument_with_expected(
        &mut self,
        argument: &StaticMachineArgument,
        expected_const_type: Option<TypeId>,
        span: SourceSpan,
    ) -> Option<TypeId> {
        if let Some(literal) = &argument.const_literal
            && let Some(value) = literal.value_u64()
        {
            return Some(self.typed.type_pool.intern_const_u64(value));
        }
        if argument.type_reference.is_valid() {
            if let TypeReferenceNode::ConstExpression(expr) = self
                .ast
                .type_references
                .type_reference(argument.type_reference)
            {
                if matches!(
                    self.ast.expressions.expression(*expr),
                    ExpressionNode::Boolean(_)
                ) {
                    return self.type_expression(*expr, Some(TypeId::BOOL));
                }
                if self.is_array_const_expression(*expr) {
                    return self.validate_const_array_expression(*expr, expected_const_type, span);
                }
            }
            return self.lower_type_reference(argument.type_reference, span);
        }
        if let Some(ident) = argument.path.last() {
            let text = ident.as_str(self.ast);
            if let Some(builtin) = builtin_type_from_name(&mut self.typed.type_pool, text) {
                return Some(builtin);
            }
            if let Some(active) = self
                .active_generic_params
                .iter()
                .rev()
                .find(|param| param.param_name == text)
                .cloned()
            {
                let param_sym = if let Some(existing) = self
                    .generic_params
                    .iter()
                    .find(|entry| {
                        entry.owner_symbol == active.owner_symbol
                            && entry.param_index == active.param_index
                    })
                    .and_then(|entry| entry.param_symbol)
                {
                    existing.raw()
                } else {
                    let synthetic = active
                        .owner_symbol
                        .wrapping_mul(1024)
                        .wrapping_add(active.param_index + 1)
                        | 0x4000_0000;
                    for entry in &mut self.generic_params {
                        if entry.owner_symbol == active.owner_symbol
                            && entry.param_index == active.param_index
                            && entry.param_symbol.is_none()
                        {
                            entry.param_symbol = SymbolId::new(synthetic);
                        }
                    }
                    synthetic
                };
                return Some(self.typed.type_pool.intern(
                    TypeKind::GenericParam,
                    param_sym,
                    active.param_index,
                    0,
                ));
            }
            // A qualified argument can name a different type with the same leaf
            // as a local declaration. Use only the declaration selected in Stage 02.
            let data_symbol = match self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
            {
                Some(symbol) => self
                    .data_names
                    .contains_key(symbol.raw())
                    .then_some(symbol.raw()),
                None => self.lookup_data_symbol_by_name_in(text, span.source_id),
            };
            if let Some(data_sym) = data_symbol {
                if let Some(app) = &argument.application
                    && !app.arguments.is_empty()
                {
                    let mut nested_args = Vec::with_capacity(app.arguments.len());
                    for sub_arg in &app.arguments {
                        self.type_argument_depth += 1;
                        let nested = self.lower_static_machine_argument(sub_arg, span);
                        self.type_argument_depth -= 1;
                        if let Some(sub_ty) = nested {
                            nested_args.push(sub_ty.raw());
                        }
                    }
                    if nested_args.len() == app.arguments.len() {
                        return Some(
                            self.typed
                                .type_pool
                                .intern_generic_instance(data_sym, &nested_args),
                        );
                    }
                }
                return Some(self.typed.type_pool.intern_data(data_sym));
            }
            if let Some(alias_sym) = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
                .filter(|sym| self.find_alias(sym.raw()).is_some())
            {
                let mut nested_args = Vec::new();
                if let Some(app) = &argument.application {
                    nested_args.reserve(app.arguments.len());
                    for sub_arg in &app.arguments {
                        self.type_argument_depth += 1;
                        let nested = self.lower_static_machine_argument(sub_arg, span);
                        self.type_argument_depth -= 1;
                        if let Some(sub_ty) = nested {
                            nested_args.push(sub_ty.raw());
                        }
                    }
                }
                if let Some(expanded) =
                    self.resolve_applied_alias_type(alias_sym.raw(), &nested_args, span)
                {
                    return Some(expanded);
                }
            }
            if self.type_argument_depth > 0 && argument.path.len() == 1 {
                let mut declarations = self.ast.roots.items.iter().filter_map(|&item| {
                    let Item::Const(constant) = self.ast.items.item(item) else {
                        return None;
                    };
                    (constant.name.source_span().source_id == span.source_id
                        && constant.name.as_str(self.ast) == text)
                        .then(|| self.resolved.item_symbol(self.dense_index, item))
                        .flatten()
                });
                if let Some(symbol) = declarations.next()
                    && declarations.next().is_none()
                {
                    return Some(self.typed.type_pool.intern_data(symbol.raw()));
                }
            }
            let selected_machine =
                if let Some(symbol) = self.resolved.static_machine_argument(ident.source_span()) {
                    self.symbol_type(symbol)
                        .map(|signature| (Some(symbol), signature))
                } else {
                    self.lookup_top_level_machine_with_symbol(text, span.source_id)
                };
            if let Some((machine_sym, sig)) = selected_machine {
                if let Some(owner_sym) = machine_sym
                    && let Some(app) = &argument.application
                    && !app.arguments.is_empty()
                {
                    let mut nested_args = Vec::with_capacity(app.arguments.len());
                    for sub_arg in &app.arguments {
                        if let Some(sub_ty) = self.lower_static_machine_argument(sub_arg, span) {
                            nested_args.push(sub_ty.raw());
                        }
                    }
                    if nested_args.len() == app.arguments.len() {
                        let sub_bindings = generic_bindings_for_owner(
                            &self.generic_params,
                            owner_sym.raw(),
                            &nested_args,
                        );
                        if !sub_bindings.is_empty() {
                            return Some(substitute_type(
                                &mut self.typed.type_pool,
                                sig,
                                &sub_bindings,
                            ));
                        }
                    }
                }
                return Some(sig);
            }
        }
        None
    }

    fn overload_argument_compatible(&self, formal: TypeId, actual: TypeId, depth: u8) -> bool {
        if depth > 8 {
            return false;
        }
        if formal == actual
            || self.is_generic_parameter_type(formal)
            || self.typed.type_pool.types_compatible(formal, actual)
        {
            return true;
        }
        if actual == TypeId::STR
            && (self.is_shared_u8_slice(formal)
                || self.typed.type_pool.row(formal).is_some_and(|row| {
                    row.kind == TypeKind::Array && TypeId::new(row.data_first) == Some(TypeId::U8)
                }))
        {
            return true;
        }
        let (Some(formal_row), Some(actual_row)) = (
            self.typed.type_pool.row(formal),
            self.typed.type_pool.row(actual),
        ) else {
            return false;
        };
        match (formal_row.kind, actual_row.kind) {
            (TypeKind::Reference, TypeKind::Reference) => {
                let access_ok = formal_row.data_second == actual_row.data_second
                    || (formal_row.data_second == REFERENCE_ACCESS_SHARED
                        && actual_row.data_second == REFERENCE_ACCESS_MUTABLE);
                access_ok
                    && TypeId::new(formal_row.data_first).is_some_and(|fi| {
                        TypeId::new(actual_row.data_first)
                            .is_some_and(|ai| self.overload_argument_compatible(fi, ai, depth + 1))
                    })
            }
            (TypeKind::Slice, TypeKind::Slice | TypeKind::Array) => {
                let empty_untyped = actual_row.kind == TypeKind::Array
                    && self.typed.type_pool.array_extent(actual) == FixedArrayExtent::Literal(0)
                    && TypeId::new(actual_row.data_first) == Some(TypeId::UNIT);
                empty_untyped
                    || TypeId::new(formal_row.data_first).is_some_and(|fe| {
                        TypeId::new(actual_row.data_first)
                            .is_some_and(|ae| self.overload_argument_compatible(fe, ae, depth + 1))
                    })
            }
            (TypeKind::Array, TypeKind::Array) => {
                TypeId::new(formal_row.data_first).is_some_and(|fe| {
                    TypeId::new(actual_row.data_first)
                        .is_some_and(|ae| self.overload_argument_compatible(fe, ae, depth + 1))
                })
            }
            (
                TypeKind::Data | TypeKind::GenericInstance,
                TypeKind::Data | TypeKind::GenericInstance,
            ) => formal_row.data_first == actual_row.data_first,
            _ => false,
        }
    }

    fn type_call_expression(
        &mut self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
        span: SourceSpan,
        expected: Option<TypeId>,
    ) -> Option<TypeId> {
        let argument_handles = self.ast.expressions.expression_handles(call.arguments);

        if self
            .resolved
            .call_route_for_expression(self.dense_index, handle)
            .is_some_and(|route| {
                matches!(
                    route.kind,
                    CallRouteKind::Requires | CallRouteKind::Ensures | CallRouteKind::Holds
                )
            })
        {
            for &argument in argument_handles {
                self.type_expression(argument, None);
            }
            return Some(TypeId::BOOL);
        }

        let has_resolved_direct_callee = call.callee.is_valid()
            && self
                .resolved
                .expression_symbol(self.dense_index, handle)
                .or_else(|| {
                    self.resolved
                        .expression_symbol(self.dense_index, call.callee)
                })
                .is_some();

        // 1. Receiver method call (`receiver.method(args...)`).
        // Static qualified calls (e.g. `FloatSemantics::add(...)`, `F64::is_finite(...)`,
        // `Identity::<Value>::identity(...)`) carry `target_is_static` or a resolved
        // `call.callee`; route those directly to branch 2.
        if call.receiver.is_valid() && !has_resolved_direct_callee && !call.target_is_static {
            // Build selection calls (`root.file(...)`, `product.executable(...)`)
            if self
                .resolved
                .call_route_for_expression(self.dense_index, handle)
                .is_some_and(|route| route.is_selection())
            {
                let _ = self.type_expression(call.receiver, None);
                for &arg in argument_handles {
                    let _ = self.type_expression(arg, None);
                }
                return Some(TypeId::UNIT);
            }

            let receiver_type = self.type_expression(call.receiver, None)?;
            let carrier = self.typed.type_pool.peel_references(receiver_type);
            let method_name = call.target.as_str(self.ast);
            let origin = if call.callee.is_valid()
                && let ExpressionNode::Member(member) = self.ast.expressions.expression(call.callee)
            {
                member.qualifier.as_ref().map(|name| name.as_str(self.ast))
            } else {
                None
            };

            // Builtin slice/array `.len()`
            if let Some(carrier_row) = self.typed.type_pool.row(carrier)
                && matches!(carrier_row.kind, TypeKind::Slice | TypeKind::Array)
                && method_name == "len"
                && argument_handles.is_empty()
            {
                return Some(TypeId::ADDRESS);
            }

            // Builtin `Atomic*` methods (`.load`, `.store`, `.swap`, `.fetch_*`, `.compare_exchange*`).
            if let Some(element_ty) = self.atomic_element_type(carrier) {
                for &arg in argument_handles {
                    let _ = self.type_expression(arg, None);
                }
                let parse_memory_ordering = |handle: ExpressionHandle| {
                    let ExpressionNode::Name { members, .. } =
                        self.ast.expressions.expression(handle)
                    else {
                        return None;
                    };
                    let idents = self.ast.expressions.identifier_path_members(*members);
                    let last = idents.last()?.as_str(self.ast);
                    language_core::atomic::MemoryOrdering::from_name(last)
                };
                match method_name {
                    "load" if !argument_handles.is_empty() => {
                        if let Some(ordering) = parse_memory_ordering(argument_handles[0])
                            && !ordering.valid_for_load()
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidAtomicOrdering,
                                self.ast.expressions.source_span(argument_handles[0]),
                                None,
                                None,
                                format!("atomic load cannot use `{}` ordering", ordering.name()),
                            );
                        }
                    }
                    "store" if argument_handles.len() >= 2 => {
                        if let Some(ordering) = parse_memory_ordering(argument_handles[1])
                            && !ordering.valid_for_store()
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidAtomicOrdering,
                                self.ast.expressions.source_span(argument_handles[1]),
                                None,
                                None,
                                format!("atomic store cannot use `{}` ordering", ordering.name()),
                            );
                        }
                    }
                    "compare_exchange"
                    | "compare_exchange_weak"
                    | "compare_exchange_once"
                    | "try_exchange"
                    | "try_exchange_once"
                        if argument_handles.len() >= 4 =>
                    {
                        if let (Some(success), Some(failure)) = (
                            parse_memory_ordering(argument_handles[2]),
                            parse_memory_ordering(argument_handles[3]),
                        ) && !failure.valid_compare_exchange_failure(success)
                        {
                            self.record_diagnostic(
                                TypeRefusalKind::InvalidAtomicOrdering,
                                self.ast.expressions.source_span(argument_handles[3]),
                                None,
                                None,
                                format!(
                                    "atomic `{method_name}` failure ordering `{}` is invalid for success ordering `{}`: failure cannot publish or be stronger than success",
                                    failure.name(),
                                    success.name()
                                ),
                            );
                        }
                    }
                    _ => {}
                }
                let atomic_domain = match self.ast.expressions.expression(call.receiver) {
                    ExpressionNode::Name { .. } => self
                        .named_binding(call.receiver)
                        .and_then(|binding| binding.domain),
                    _ => None,
                };
                if atomic_domain.is_some() {
                    let check_atomic_operand_domain =
                        |this: &mut Self, operand: ExpressionHandle| {
                            if matches!(
                                this.typed.type_pool.kind(element_ty),
                                Some(TypeKind::Int | TypeKind::Bool | TypeKind::Float)
                            ) && let Some(supplied) = this.known_supplied_domain(operand)
                                && supplied != atomic_domain
                            {
                                this.record_diagnostic(
                                    TypeRefusalKind::DomainConstraint,
                                    this.ast.expressions.source_span(operand),
                                    Some(element_ty),
                                    Some(element_ty),
                                    "atomic operand must have the cell's exact resident type, including its domains".to_owned(),
                                );
                            }
                        };
                    match method_name {
                        "store" | "swap" if !argument_handles.is_empty() => {
                            check_atomic_operand_domain(self, argument_handles[0]);
                        }
                        "compare_exchange" | "compare_exchange_weak" | "compare_exchange_once"
                            if argument_handles.len() >= 2 =>
                        {
                            check_atomic_operand_domain(self, argument_handles[0]);
                            check_atomic_operand_domain(self, argument_handles[1]);
                        }
                        _ => {}
                    }
                }
                use language_core::atomic::AtomicCompareExchangeOutcomeIdentity as Outcome;
                let outcome = match method_name {
                    "compare_exchange_weak" => Some(Outcome::AtomicCompareExchangeOutcome),
                    name => Outcome::from_member(name),
                };
                if let Some(outcome) = outcome {
                    let Some(symbol) = self.installed_data(
                        IntrinsicDeclaration::AtomicOutcome(outcome),
                        Some(span.source_id),
                    ) else {
                        self.record_refusal(TypeRefusalKind::UndeclaredType, span, None, None);
                        return None;
                    };
                    return Some(
                        self.typed
                            .type_pool
                            .intern_generic_instance(symbol.raw(), &[element_ty.raw()]),
                    );
                }
                return match method_name {
                    "store" => Some(TypeId::UNIT),
                    "load" | "swap" | "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or"
                    | "fetch_xor" | "fetch_min" | "fetch_max" => Some(element_ty),
                    _ => {
                        self.record_refusal(
                            TypeRefusalKind::NotCallable,
                            span,
                            None,
                            Some(receiver_type),
                        );
                        None
                    }
                };
            }

            let owner_symbol = self
                .typed
                .type_pool
                .row(carrier)
                .filter(|row| matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance))
                .map(|row| row.data_first);

            if let Some(owner) = owner_symbol
                && origin.is_none()
                && let Some(method) = self
                    .attached_methods
                    .iter()
                    .find(|entry| entry.owner_symbol == owner && entry.method_name == method_name)
                    .cloned()
            {
                if let (Some(expr_slot), Some(method_sym)) = (
                    self.dense_index.expression_slot(handle),
                    method.method_symbol,
                ) {
                    self.typed.record_call_target(expr_slot, method_sym.raw());
                }
                let mut bindings = Vec::new();
                if let Some(carrier_row) = self.typed.type_pool.row(carrier)
                    && carrier_row.kind == TypeKind::GenericInstance
                {
                    let carrier_args = self
                        .typed
                        .type_pool
                        .arguments_slice(carrier_row.data_second, carrier_row.data_third)
                        .to_vec();
                    bindings.extend(generic_bindings_for_owner(
                        &self.generic_params,
                        owner,
                        &carrier_args,
                    ));
                }
                let explicit_args = self.lower_explicit_call_type_arguments(
                    handle,
                    call,
                    method.generic_owner_symbol,
                    span,
                );
                if let Some(gen_owner) = method.generic_owner_symbol
                    && !explicit_args.is_empty()
                {
                    bindings.extend(generic_bindings_for_owner(
                        &self.generic_params,
                        gen_owner,
                        &explicit_args,
                    ));
                }
                return self.check_signature_call(
                    handle,
                    method.signature_type,
                    method.generic_owner_symbol,
                    Some((call.receiver, receiver_type)),
                    argument_handles,
                    bindings,
                    span,
                );
            }

            if let Some(owner) = owner_symbol
                && let Some(field_ty) =
                    self.operation_field(owner, method_name, origin)
                        .or_else(|| {
                            origin
                                .is_none()
                                .then(|| self.lookup_data_field_by_name(owner, method_name))
                                .flatten()
                                .map(|(_, field_type)| field_type)
                        })
            {
                let mut bindings = Vec::new();
                if let Some(carrier_row) = self.typed.type_pool.row(carrier)
                    && carrier_row.kind == TypeKind::GenericInstance
                {
                    let carrier_args = self
                        .typed
                        .type_pool
                        .arguments_slice(carrier_row.data_second, carrier_row.data_third)
                        .to_vec();
                    bindings.extend(generic_bindings_for_owner(
                        &self.generic_params,
                        owner,
                        &carrier_args,
                    ));
                }
                return self.check_signature_call(
                    handle,
                    field_ty,
                    None,
                    None,
                    argument_handles,
                    bindings,
                    span,
                );
            }

            if let Some(owner) = owner_symbol
                && let Some(result_ty) = self.type_build_facet_method_call(
                    owner,
                    method_name,
                    call.machine_arguments.len(),
                    argument_handles,
                    handle,
                )
            {
                return Some(result_ty);
            }

            self.record_diagnostic(
                TypeRefusalKind::NotCallable,
                span,
                None,
                Some(receiver_type),
                format!("this call has no visible declaration in its source scope for member `{method_name}` (NotCallable)"),
            );
            return None;
        }

        // 2. Direct / qualified / overloaded / generic / sibling-state call.
        let mut target_symbol = self
            .resolved
            .expression_symbol(self.dense_index, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, call.callee)
                    })
                    .flatten()
            });

        if target_symbol.is_some_and(|symbol| self.resolved.variant_owner(symbol).is_some()) {
            self.record_diagnostic(
                TypeRefusalKind::NotCallable,
                span,
                None,
                None,
                "this call names a case of a sum, and a case is not a machine".to_owned(),
            );
            return None;
        }

        // Disambiguate same-arity free machine overloads by argument types when needed.
        if let Some(sym) = target_symbol
            && let Some(overload_entry) = self.resolved.machine_overload(sym)
        {
            let candidates: Vec<SymbolId> = self
                .resolved
                .machine_overloads
                .iter()
                .filter(|entry| entry.group == overload_entry.group)
                .map(|entry| entry.machine_symbol)
                .collect();
            if candidates.len() > 1 {
                let mut same_arity_candidates = Vec::new();
                for &candidate in &candidates {
                    if let Some(sig) = self.symbol_type(candidate)
                        && let Some(row) = self.typed.type_pool.row(sig)
                        && row.kind == TypeKind::Machine
                        && row.data_second as usize == argument_handles.len()
                    {
                        same_arity_candidates.push((candidate, sig));
                    }
                }
                if same_arity_candidates.len() == 1 {
                    target_symbol = Some(same_arity_candidates[0].0);
                } else if same_arity_candidates.len() > 1 {
                    let arg_types: Vec<Option<TypeId>> = argument_handles
                        .iter()
                        .map(|&arg| self.type_expression(arg, None))
                        .collect();
                    if let Some((winning_sym, _)) =
                        same_arity_candidates.iter().find(|&&(_, sig)| {
                            let Some(row) = self.typed.type_pool.row(sig) else {
                                return false;
                            };
                            let params = self
                                .typed
                                .type_pool
                                .arguments_slice(row.data_first, row.data_second);
                            params.iter().zip(arg_types.iter()).all(|(&p_raw, &a_opt)| {
                                let Some(formal) = TypeId::new(p_raw) else {
                                    return false;
                                };
                                let Some(actual) = a_opt else {
                                    return false;
                                };
                                self.overload_argument_compatible(formal, actual, 0)
                            })
                        })
                    {
                        target_symbol = Some(*winning_sym);
                    }
                }
            }
        }

        if let (Some(expression_slot), Some(symbol)) =
            (self.dense_index.expression_slot(handle), target_symbol)
        {
            self.typed.record_call_target(expression_slot, symbol.raw());
        }

        let target_spelling = call.target.as_str(self.ast);
        let quotient_op = match target_spelling {
            "Quotient::lift" => Some("lift"),
            "Quotient::define" => Some("define"),
            _ if call.callee.is_valid() => {
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(call.callee)
                {
                    let idents = self.ast.expressions.identifier_path_members(*members);
                    if idents.len() >= 2 && idents[idents.len() - 2].as_str(self.ast) == "Quotient"
                    {
                        match idents[idents.len() - 1].as_str(self.ast) {
                            "lift" => Some("lift"),
                            "define" => Some("define"),
                            _ => None,
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(op_name) = quotient_op {
            let mut first_arg_ty = None;
            for &arg in argument_handles {
                let arg_ty = self.type_expression(arg, None);
                if first_arg_ty.is_none() {
                    first_arg_ty = arg_ty;
                }
            }
            if op_name == "define"
                && let Some(quotient_ty) = first_arg_ty
            {
                return Some(quotient_ty);
            }
            let static_args: &[syntax_trees::expression::StaticMachineArgument] =
                if !call.machine_arguments.is_empty() {
                    &call.machine_arguments
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(application),
                        ..
                    } = self.ast.expressions.expression(call.callee)
                {
                    &application.arguments
                } else {
                    &[]
                };
            if let Some(op_arg) = static_args.first()
                && let Some(op_ident) = op_arg.selected_members(self.ast).last()
            {
                let op_symbol = self
                    .resolved
                    .static_machine_argument(op_ident.source_span())
                    .or_else(|| {
                        let op_name = op_ident.as_str(self.ast);
                        self.ast.roots.items.iter().find_map(|&item_handle| {
                            let Item::Machine(machine) = self.ast.items.item(item_handle) else {
                                return None;
                            };
                            (machine.name.as_str(self.ast) == op_name)
                                .then(|| self.resolved.item_symbol(self.dense_index, item_handle))
                                .flatten()
                        })
                    });
                if let Some(op_sym) = op_symbol
                    && let Some(op_sig_ty) = self.symbol_type(op_sym)
                    && let Some(row) = self.typed.type_pool.row(op_sig_ty)
                    && row.kind == TypeKind::Machine
                {
                    return Some(TypeId::new(row.data_third).unwrap_or(TypeId::UNIT));
                }
            }
            return Some(TypeId::UNIT);
        }

        let description = match (call.target_is_static
            && !call.receiver.is_valid()
            && argument_handles.len() == 1)
            .then(|| {
                self.resolved
                    .build_operation_for_expression(self.dense_index, handle)
            })
            .flatten()
        {
            Some(BuildOperation::ParameterDescription) => {
                Some(ReflectionDeclaration::ParameterInfo)
            }
            Some(BuildOperation::FieldDescription) => Some(ReflectionDeclaration::FieldInfo),
            Some(BuildOperation::CaseDescription) => Some(ReflectionDeclaration::CaseInfo),
            _ => None,
        };
        if let Some(expected) = description {
            let result =
                target_symbol.and_then(|target| self.product_description_result(target, expected));
            if result.is_none() {
                self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
            }
            return result;
        }

        let callee_name = if !call.target.as_str(self.ast).is_empty() {
            call.target.as_str(self.ast)
        } else if call.callee.is_valid()
            && let ExpressionNode::Name { members, .. } =
                self.ast.expressions.expression(call.callee)
        {
            self.ast
                .expressions
                .identifier_path_members(*members)
                .last()
                .map_or("", |ident| ident.as_str(self.ast))
        } else {
            ""
        };
        if call.callee.is_valid() {
            self.check_visitor_binders(handle, call);
        }
        let qualified = (call.target_is_static && call.receiver.is_valid())
            || (call.callee.is_valid()
                && matches!(self.ast.expressions.expression(call.callee), ExpressionNode::Name { members, .. } if members.len() >= 2));
        let owner_symbol = if qualified {
            let receiver = call
                .receiver
                .is_valid()
                .then(|| {
                    self.resolved
                        .expression_symbol(self.dense_index, call.receiver)
                })
                .flatten();
            receiver
                .or(target_symbol)
                .map(|selected| self.method_owner(selected))
        } else {
            None
        };
        let mut receiver_type_args = Vec::new();
        if call.target_is_static && call.receiver.is_valid() {
            let arguments = match self.ast.expressions.expression(call.receiver) {
                ExpressionNode::Name {
                    application: Some(application),
                    ..
                } => {
                    for argument in &application.arguments {
                        if let Some(value) = self.lower_static_machine_argument(argument, span) {
                            receiver_type_args.push(value);
                        }
                    }
                    None
                }
                ExpressionNode::RequirementBinding(binding) => Some(binding.trait_arguments),
                ExpressionNode::TypeExpression(reference) => {
                    match self.ast.type_references.type_reference(*reference) {
                        TypeReferenceNode::Generic { arguments, .. } => Some(*arguments),
                        _ => None,
                    }
                }
                _ => None,
            };
            if let Some(arguments) = arguments {
                for &argument in self.ast.type_references.type_reference_handles(arguments) {
                    if let Some(value) = self.lower_type_reference(argument, span) {
                        receiver_type_args.push(value);
                    }
                }
            }
        }

        if syntax_trees::root_bindings::is_root_binding_candidate(self.ast, call)
            && argument_handles.len() == 3
        {
            let _ = self.type_expression(argument_handles[0], None);
            if self
                .resolved
                .expression_symbol(self.dense_index, argument_handles[1])
                .is_some()
            {
                let _ = self.type_expression(argument_handles[1], None);
            }
            if self
                .resolved
                .expression_symbol(self.dense_index, argument_handles[2])
                .is_some()
            {
                let _ = self.type_expression(argument_handles[2], None);
            }
            return Some(TypeId::UNIT);
        }

        // Designated compiler-owned `Build::service::<Service>(builder)` always returns
        // `BoundaryServiceReference` even when another module defines a machine named `service`.
        let build_service = self
            .resolved
            .call_route_for_expression(self.dense_index, handle)
            .is_some_and(|route| {
                matches!(
                    route.kind,
                    CallRouteKind::DesignatedBuild(BuildCall::Service)
                )
            });
        if build_service && argument_handles.len() == 1 {
            for &arg_handle in argument_handles {
                let _ = self.type_expression(arg_handle, None);
            }
            let ref_ty = self
                .lookup_data_symbol_by_name("BoundaryServiceReference")
                .map(|sym| self.typed.type_pool.intern_data(sym))
                .unwrap_or(TypeId::UNIT);
            return Some(ref_ty);
        }

        // Built-in contract separation term `separate(left, right, ...)` always takes precedence
        // inside contract clauses even when another module defines a user machine named `separate`.
        if self.in_contract
            && !call.receiver.is_valid()
            && !qualified
            && callee_name == "separate"
            && argument_handles.len() >= 2
        {
            let mut first_arg_type = None;
            for (idx, &arg_handle) in argument_handles.iter().enumerate() {
                let arg_ty = self.type_expression(arg_handle, None);
                if idx == 0 {
                    first_arg_type = arg_ty;
                }
            }
            return first_arg_type.or(Some(TypeId::UNIT));
        }

        let mut trait_call_bindings: Vec<(u32, TypeId)> = Vec::new();
        let mut inherited_method = None;
        let mut trait_method_generic_owner: Option<u32> = None;
        let mut selected_trait_method = None;
        let callee_type = if let Some(symbol) = target_symbol {
            // A qualified call cannot select a local merely because the leaf matches.
            let local_name = if qualified { "" } else { callee_name };
            self.lookup_local(Some(symbol), local_name)
                .map(|entry| entry.type_id)
                .or_else(|| {
                    // Plain names also use static call syntax. A nested machine
                    // is visible here only when no owner qualifies the call.
                    (!qualified)
                        .then(|| {
                            self.active_machine_states
                                .iter()
                                .rev()
                                .find(|(name, _)| *name == callee_name)
                                .map(|(_, sig)| *sig)
                        })
                        .flatten()
                })
                .or_else(|| self.symbol_type(symbol))
                .or_else(|| {
                    // `const` generic callable parameter (e.g. `machine apply<const F: Step>(...) { F(x) }`).
                    self.active_generic_params
                        .iter()
                        .rev()
                        .find(|param| param.is_const && param.param_name == local_name)
                        .and_then(|param| param.const_type)
                })
                .or_else(|| {
                    // Named conformance member call (e.g. `SelectedCombine::probe(...)`).
                    let owner = owner_symbol?;
                    let entry = self.conformance_method_entry(owner, callee_name)?;
                    let sig = entry.signature;
                    let conf_sym = entry.conformance_symbol;
                    inherited_method = entry.inherited.map(|method| (conf_sym, method));
                    if !receiver_type_args.is_empty() {
                        let raw_args: Vec<u32> =
                            receiver_type_args.iter().map(|ty| ty.raw()).collect();
                        trait_call_bindings =
                            generic_bindings_for_owner(&self.generic_params, conf_sym, &raw_args);
                    }
                    Some(sig)
                })
                .or_else(|| {
                    // Trait / boundary-trait static call (e.g. `Mark::read()`, `Identity::<Value>::identity(...)`,
                    // or `const Implementation: Reading<Minimum>` -> `Implementation::read()`).
                    let owner = owner_symbol?;
                    let resolved_trait =
                        self.lookup_trait_method_by_symbol(owner.raw(), callee_name);
                    if let Some(method) = resolved_trait {
                        let trait_sym = method.id.trait_symbol;
                        let sig = method.signature_type;
                        let method_gen_owner = method.method_generic_owner;
                        selected_trait_method = Some(method.id);
                        trait_method_generic_owner = Some(method_gen_owner);
                        if !receiver_type_args.is_empty() {
                            let raw_args: Vec<u32> =
                                receiver_type_args.iter().map(|ty| ty.raw()).collect();
                            trait_call_bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                trait_sym,
                                &raw_args,
                            );
                        }
                        return Some(sig);
                    }
                    let const_param_ty = self
                        .generic_params
                        .iter()
                        .rev()
                        .find(|param| param.is_const && param.param_symbol == Some(owner))
                        .and_then(|param| param.const_type)?;
                    let trait_row = self.typed.type_pool.row(const_param_ty)?;
                    if !matches!(trait_row.kind, TypeKind::Data | TypeKind::GenericInstance) {
                        return None;
                    }
                    let trait_sym = trait_row.data_first;
                    let method = self.lookup_trait_method_by_symbol(trait_sym, callee_name)?;
                    selected_trait_method = Some(method.id);
                    let sig = method.signature_type;
                    let method_gen_owner = method.method_generic_owner;
                    trait_method_generic_owner = Some(method_gen_owner);
                    if trait_row.kind == TypeKind::GenericInstance {
                        let raw_args = self
                            .typed
                            .type_pool
                            .arguments_slice(trait_row.data_second, trait_row.data_third)
                            .to_vec();
                        trait_call_bindings =
                            generic_bindings_for_owner(&self.generic_params, trait_sym, &raw_args);
                    }
                    Some(sig)
                })
        } else if call.target_is_static
            && let Some(owner) = owner_symbol
        {
            self.conformance_method_entry(owner, callee_name)
                .map(|entry| {
                    let sig = entry.signature;
                    let conf_sym = entry.conformance_symbol;
                    inherited_method = entry.inherited.map(|method| (conf_sym, method));
                    if !receiver_type_args.is_empty() {
                        let raw_args: Vec<u32> =
                            receiver_type_args.iter().map(|ty| ty.raw()).collect();
                        trait_call_bindings =
                            generic_bindings_for_owner(&self.generic_params, conf_sym, &raw_args);
                    }
                    sig
                })
                .or_else(|| {
                    let method = self.lookup_trait_method_by_symbol(owner.raw(), callee_name)?;
                    selected_trait_method = Some(method.id);
                    let trait_sym = method.id.trait_symbol;
                    let sig = method.signature_type;
                    trait_method_generic_owner = Some(method.method_generic_owner);
                    if !receiver_type_args.is_empty() {
                        let raw_args: Vec<u32> =
                            receiver_type_args.iter().map(|ty| ty.raw()).collect();
                        trait_call_bindings =
                            generic_bindings_for_owner(&self.generic_params, trait_sym, &raw_args);
                    }
                    Some(sig)
                })
        } else if call.callee.is_valid() {
            self.type_expression(call.callee, None)
        } else {
            let state_name = call.target.as_str(self.ast);
            self.active_machine_states
                .iter()
                .rev()
                .find(|(name, _)| *name == state_name)
                .map(|(_, sig)| *sig)
        };

        let Some(signature_type) = callee_type else {
            // If Stage 02 resolved the call to a builtin / proof-kernel symbol (not a user Machine),
            // type its arguments cleanly without emitting a spurious NotCallable refusal.
            if let Some(target) = target_symbol {
                for &arg in argument_handles {
                    let _ = self.type_expression(arg, None);
                }
                if matches!(
                    self.resolved
                        .call_route_for_expression(self.dense_index, handle)
                        .map(|route| route.kind),
                    Some(CallRouteKind::DataLayout(_))
                ) {
                    if call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(application),
                            ..
                        } = self.ast.expressions.expression(call.callee)
                    {
                        for static_arg in &application.arguments {
                            if static_arg.type_reference.is_valid() {
                                let _ = self.lower_type_reference(static_arg.type_reference, span);
                            } else if let Some(ty) =
                                self.lower_static_machine_argument(static_arg, span)
                                && let Some(callee_slot) =
                                    self.dense_index.expression_slot(call.callee)
                            {
                                self.typed.bind_expression_type(callee_slot, ty);
                            }
                        }
                    }
                    for static_arg in &call.machine_arguments {
                        if static_arg.type_reference.is_valid() {
                            let _ = self.lower_type_reference(static_arg.type_reference, span);
                        } else if let Some(ty) =
                            self.lower_static_machine_argument(static_arg, span)
                            && let Some(callee_slot) = self.dense_index.expression_slot(call.callee)
                        {
                            self.typed.bind_expression_type(callee_slot, ty);
                        }
                    }
                    for static_arg in &call.machine_arguments {
                        if static_arg.type_reference.is_valid() {
                            let _ = self.lower_type_reference(static_arg.type_reference, span);
                        }
                    }
                    return Some(TypeId::U64);
                }
                return match self.resolved.intrinsic(target.raw()) {
                    Some(IntrinsicDeclaration::CodeLayout) => {
                        if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(application),
                                ..
                            } = self.ast.expressions.expression(call.callee)
                        {
                            for static_arg in &application.arguments {
                                if static_arg.type_reference.is_valid() {
                                    let _ =
                                        self.lower_type_reference(static_arg.type_reference, span);
                                }
                            }
                        }
                        for static_arg in &call.machine_arguments {
                            if static_arg.type_reference.is_valid() {
                                let _ = self.lower_type_reference(static_arg.type_reference, span);
                            }
                        }
                        let layout_symbol = self
                            .resolved
                            .intrinsics
                            .iter()
                            .find_map(|&(sym, kind)| {
                                (kind == IntrinsicDeclaration::CodeLayoutRecord)
                                    .then_some(sym.raw())
                            })
                            .or_else(|| {
                                self.lookup_data_symbol_by_name_in("CodeLayout", span.source_id)
                            });
                        let layout_ty = layout_symbol
                            .map(|sym| self.typed.type_pool.intern_data(sym))
                            .unwrap_or(TypeId::UNIT);
                        Some(layout_ty)
                    }
                    _ if build_service => {
                        let ref_ty = self
                            .lookup_data_symbol_by_name("BoundaryServiceReference")
                            .map(|sym| self.typed.type_pool.intern_data(sym))
                            .unwrap_or(TypeId::UNIT);
                        Some(ref_ty)
                    }
                    Some(IntrinsicDeclaration::Identity | IntrinsicDeclaration::Predicate) => {
                        Some(TypeId::BOOL)
                    }
                    Some(IntrinsicDeclaration::Snapshot | IntrinsicDeclaration::Old) => {
                        argument_handles
                            .first()
                            .and_then(|&arg| self.dense_index.expression_slot(arg))
                            .and_then(|slot| self.typed.expression_type(slot))
                            .or(Some(TypeId::UNIT))
                    }
                    Some(IntrinsicDeclaration::Embed) => Some(TypeId::UNTYPED_INT),
                    Some(IntrinsicDeclaration::Extent) => Some(TypeId::U64),
                    Some(IntrinsicDeclaration::Address) => Some(TypeId::ADDRESS),
                    _ if let Some(&(_, math_handle)) = self
                        .resolved
                        .mathematical_definitions
                        .iter()
                        .find(|(symbol, _)| *symbol == target) =>
                    {
                        let math_def = self.ast.root_mathematical_definition(math_handle);
                        let math_owner = target.raw();
                        let saved_generics =
                            self.push_generic_parameters(math_owner, math_def.type_parameters);
                        let result_ty = if math_def.result.is_valid()
                            && let syntax_trees::item::MathematicalTypeNode::Ordinary(type_ref) =
                                self.ast.items.mathematical_type(math_def.result)
                            && type_ref.is_valid()
                        {
                            let is_prop_sort = matches!(
                                self.resolved
                                    .type_symbol(self.dense_index, *type_ref)
                                    .and_then(|symbol| self.resolved.intrinsic(symbol.raw())),
                                Some(
                                    IntrinsicDeclaration::Strict
                                        | IntrinsicDeclaration::Proposition
                                        | IntrinsicDeclaration::Identity
                                        | IntrinsicDeclaration::TypeWitness
                                )
                            );
                            if is_prop_sort {
                                TypeId::BOOL
                            } else {
                                self.lower_type_reference(*type_ref, span)
                                    .unwrap_or(TypeId::BOOL)
                            }
                        } else {
                            TypeId::BOOL
                        };
                        let math_params =
                            self.ast.items.mathematical_parameters(math_def.parameters);
                        let final_ty = if argument_handles.len() < math_params.len() {
                            let mut remaining_param_types =
                                Vec::with_capacity(math_params.len() - argument_handles.len());
                            for &param_handle in &math_params[argument_handles.len()..] {
                                let param = self.ast.items.mathematical_parameter(param_handle);
                                let param_ty = if param.ty.is_valid()
                                    && let syntax_trees::item::MathematicalTypeNode::Ordinary(
                                        type_ref,
                                    ) = self.ast.items.mathematical_type(param.ty)
                                    && type_ref.is_valid()
                                {
                                    self.lower_type_reference(*type_ref, span)
                                        .unwrap_or(TypeId::UNIT)
                                } else {
                                    TypeId::UNIT
                                };
                                remaining_param_types.push(param_ty);
                            }
                            self.typed
                                .type_pool
                                .intern_machine(&remaining_param_types, result_ty)
                        } else {
                            result_ty
                        };
                        self.active_generic_params.truncate(saved_generics);
                        Some(final_ty)
                    }
                    _ => {
                        let quotient_op = if call.callee.is_valid()
                            && let ExpressionNode::Name { members, .. } =
                                self.ast.expressions.expression(call.callee)
                        {
                            let path = self.ast.expressions.identifier_path_members(*members);
                            match path {
                                [owner, member]
                                    if owner.as_str(self.ast) == "Quotient"
                                        && matches!(member.as_str(self.ast), "lift" | "define") =>
                                {
                                    Some(member.as_str(self.ast))
                                }
                                [joined] if joined.as_str(self.ast) == "Quotient::lift" => {
                                    Some("lift")
                                }
                                [joined] if joined.as_str(self.ast) == "Quotient::define" => {
                                    Some("define")
                                }
                                _ => None,
                            }
                        } else if call.target_is_static
                            && call.receiver.is_valid()
                            && matches!(call.target.as_str(self.ast), "lift" | "define")
                            && let ExpressionNode::Name { members, .. } =
                                self.ast.expressions.expression(call.receiver)
                            && let [owner] = self.ast.expressions.identifier_path_members(*members)
                            && owner.as_str(self.ast) == "Quotient"
                        {
                            Some(call.target.as_str(self.ast))
                        } else {
                            None
                        };
                        if let Some(op_name) = quotient_op {
                            if op_name == "define"
                                && let Some(expected_ty) = expected
                            {
                                Some(expected_ty)
                            } else {
                                let static_args = if !call.machine_arguments.is_empty() {
                                    &call.machine_arguments[..]
                                } else if call.callee.is_valid()
                                    && let ExpressionNode::Name {
                                        application: Some(app),
                                        ..
                                    } = self.ast.expressions.expression(call.callee)
                                {
                                    &app.arguments[..]
                                } else {
                                    &[]
                                };
                                let lifted_return = static_args
                                    .first()
                                    .and_then(|arg| {
                                        self.resolved.static_argument_symbol(self.dense_index, arg)
                                    })
                                    .and_then(|sym| {
                                        self.typed.symbol_type(sym.zero_based_index() as u32)
                                    })
                                    .and_then(|sig_ty| self.typed.type_pool.row(sig_ty))
                                    .filter(|row| row.kind == TypeKind::Machine)
                                    .and_then(|row| TypeId::new(row.data_third));
                                lifted_return.or(expected).or(Some(TypeId::UNIT))
                            }
                        } else {
                            Some(TypeId::UNIT)
                        }
                    }
                };
            }
            self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
            return None;
        };

        if let Some(method) = selected_trait_method
            && method.trait_symbol != 0
            && let Some(slot) = self.dense_index.expression_slot(handle)
        {
            self.typed.record_trait_method(slot, method);
        }

        // Reflection primitives `|reflect|::callable(decl)`, `|reflect|::field(decl)`, and
        // `|reflect|::parameter(decl)` declare a placeholder `declaration: ()` parameter while
        // accepting any declaration path.
        if target_symbol.and_then(|symbol| self.resolved.intrinsic(symbol.raw()))
            == Some(IntrinsicDeclaration::Reflection)
            && argument_handles.len() == 1
            && let Some(sig_row) = self.typed.type_pool.row(signature_type)
            && sig_row.kind == TypeKind::Machine
            && sig_row.data_second == 1
            && self
                .typed
                .type_pool
                .arguments_slice(sig_row.data_first, sig_row.data_second)
                .first()
                .copied()
                == Some(TypeId::UNIT.raw())
        {
            return TypeId::new(sig_row.data_third);
        }

        if let Some((conformance_symbol, method)) = inherited_method
            && let Some(expression_slot) = self.dense_index.expression_slot(handle)
        {
            // Close the supplier in its defining scope, before the method can shadow it.
            let trait_application =
                self.substitute_and_expand_aliases(method.application, &trait_call_bindings, span);
            self.typed
                .record_trait_default_call(typed_trees::side_table::TraitDefaultCall {
                    expression_slot,
                    conformance_symbol,
                    trait_application,
                    signature_index: method.signature_index,
                    member_index: method.member_index,
                });
            trait_method_generic_owner = Some(method.method_owner);
        }
        let generic_owner = trait_method_generic_owner.or_else(|| target_symbol.map(SymbolId::raw));
        let explicit_args =
            self.lower_explicit_call_type_arguments(handle, call, generic_owner, span);
        if let Some(owner) = generic_owner {
            let static_args: &[StaticMachineArgument] = if !call.machine_arguments.is_empty() {
                &call.machine_arguments
            } else if call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = self.ast.expressions.expression(call.callee)
            {
                &app.arguments
            } else {
                &[]
            };
            if !static_args.is_empty() {
                let call_bindings =
                    generic_bindings_for_owner(&self.generic_params, owner, &explicit_args);
                self.check_boolean_arguments(owner, static_args, &call_bindings, span);
                self.check_const_trait_arguments(owner, static_args, &call_bindings, span);
                let requirements: Vec<_> = self
                    .const_param_callable_requirements
                    .iter()
                    .filter(|(candidate, ..)| *candidate == owner)
                    .cloned()
                    .collect();
                for (_, position, required, arguments) in requirements {
                    let Some(argument) = static_args.get(position as usize) else {
                        continue;
                    };
                    let Some(selected) = self
                        .resolved
                        .static_argument_symbol(self.dense_index, argument)
                    else {
                        continue;
                    };
                    let Some(name) = argument.selected_members(self.ast).last() else {
                        continue;
                    };
                    let Some(required_owner) = SymbolId::new(required.trait_symbol) else {
                        continue;
                    };
                    let Some(required_method) = self
                        .find_trait_schema(required.trait_symbol)
                        .and_then(|schema| schema.methods.get(required.signature_index as usize))
                        .map(|member| member.name.clone())
                    else {
                        self.record_refusal(
                            TypeRefusalKind::ContractMismatch,
                            name.source_span(),
                            None,
                            None,
                        );
                        continue;
                    };
                    let expected: Vec<TypeId> = arguments
                        .iter()
                        .map(|&argument| {
                            substitute_type(&mut self.typed.type_pool, argument, &call_bindings)
                        })
                        .collect();
                    let matches_arguments = |actual: &[TypeId]| {
                        actual.len() == expected.len()
                            && actual.iter().zip(&expected).all(|(&supplied, &required)| {
                                self.types_compatible_for_conformance(required, supplied, 0)
                            })
                    };
                    if let Some(implementation) = self.resolved.conformance_member_owner(selected) {
                        let supplied = self.typed.projected_method(selected.raw());
                        let application = self
                            .conformance_keys
                            .iter()
                            .find(|key| key.alias_symbol == Some(implementation));
                        if application.is_some_and(|key| {
                            !self.callback_lifetimes_match(
                                &key.lifetimes,
                                argument,
                                &arguments,
                                static_args,
                            )
                        }) {
                            let parameter = self
                                .generic_params
                                .iter()
                                .find(|parameter| {
                                    parameter.owner_symbol == owner
                                        && parameter.param_index == position
                                })
                                .map(|parameter| parameter.param_name.as_str())
                                .expect("registered callback parameter");
                            self.record_diagnostic(TypeRefusalKind::ContractMismatch, name.source_span(), None, None,
                                format!("callback must satisfy the exact requirement of `{parameter}` including lifetime arguments"));
                        } else if supplied != Some(required)
                            || !application
                                .is_some_and(|key| matches_arguments(&key.argument_types))
                        {
                            let binding = supplied
                                .and_then(|method| {
                                    let schema = self.find_trait_schema(method.trait_symbol)?;
                                    let member =
                                        schema.methods.get(method.signature_index as usize)?;
                                    Some(format!("{}::{}", schema.name, member.name))
                                })
                                .unwrap_or_else(|| "unresolved requirement".to_owned());
                            self.record_diagnostic(TypeRefusalKind::ContractMismatch, name.source_span(), None, None,
                                format!("callback is bound to `{binding}` with a different requirement or application"));
                        }
                    } else if self
                        .top_level_machine_by_symbol
                        .contains_key(selected.raw())
                    {
                        let satisfies = self.machine_satisfies.iter().any(
                            |(machine, contract, method, actual, lifetimes)| {
                                *machine == selected
                                    && self.trait_inherits_or_equals(*contract, required_owner)
                                    && (method.is_empty() || *method == required_method)
                                    && matches_arguments(actual)
                                    && self.callback_lifetimes_match(
                                        lifetimes,
                                        argument,
                                        &arguments,
                                        static_args,
                                    )
                            },
                        );
                        if !satisfies {
                            let parameter = self
                                .generic_params
                                .iter()
                                .find(|parameter| {
                                    parameter.owner_symbol == owner
                                        && parameter.param_index == position
                                })
                                .map(|parameter| parameter.param_name.as_str())
                                .expect("registered callback parameter");
                            self.record_diagnostic(TypeRefusalKind::ContractMismatch, name.source_span(), None, None,
                                format!("callback `{}` must satisfy the exact requirement of `{parameter}`", name.as_str(self.ast)));
                        }
                    }
                }
            }
        }
        let mut bindings = trait_call_bindings;
        if let (Some(owner), false) = (generic_owner, explicit_args.is_empty()) {
            bindings.extend(generic_bindings_for_owner(
                &self.generic_params,
                owner,
                &explicit_args,
            ));
            let const_entries: Vec<(u32, Option<TypeId>)> = self
                .generic_params
                .iter()
                .filter(|entry| entry.owner_symbol == owner && entry.is_const)
                .map(|entry| (entry.param_index, entry.const_type))
                .collect();
            let total_entries = self
                .generic_params
                .iter()
                .filter(|entry| entry.owner_symbol == owner)
                .count();
            let align_const =
                explicit_args.len() < total_entries && explicit_args.len() == const_entries.len();
            for (const_idx, (param_index, const_ty_opt)) in const_entries.into_iter().enumerate() {
                let arg_pos = if align_const {
                    const_idx
                } else {
                    param_index as usize
                };
                if let (Some(formal_const_ty), Some(&arg_raw)) =
                    (const_ty_opt, explicit_args.get(arg_pos))
                    && let Some(actual_arg_ty) = TypeId::new(arg_raw)
                {
                    infer_generic_bindings(
                        &mut self.typed.type_pool,
                        &self.generic_params,
                        owner,
                        formal_const_ty,
                        actual_arg_ty,
                        &mut bindings,
                    );
                }
            }
        }

        if let Some(method_owner) = trait_method_generic_owner {
            let matched_method = self
                .trait_schemas
                .iter()
                .rev()
                .flat_map(|schema| schema.methods.iter())
                .find(|method| {
                    selected_trait_method.map_or_else(
                        || method.method_generic_owner == method_owner,
                        |selected| method.id == selected,
                    )
                })
                .map(|method| (method.signature_handle, method.parameter_domains.clone()));
            if let Some((sig_handle, param_domains)) = matched_method {
                for (index, &arg_handle) in argument_handles.iter().enumerate() {
                    if let Some(Some(expected_domain)) = param_domains.get(index)
                        && self.is_pure_nominal_domain(*expected_domain)
                        && let Some(supplied) = self.known_supplied_domain(arg_handle)
                        && supplied != Some(*expected_domain)
                    {
                        let message = self.domain_constraint_message(
                            Some(*expected_domain),
                            supplied,
                            Destination::Argument,
                        );
                        self.record_diagnostic(
                            TypeRefusalKind::DomainConstraint,
                            self.ast.expressions.source_span(arg_handle),
                            None,
                            None,
                            message,
                        );
                    }
                }
                let static_args: &[StaticMachineArgument] = if !call.machine_arguments.is_empty() {
                    &call.machine_arguments
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } = self.ast.expressions.expression(call.callee)
                {
                    &app.arguments
                } else {
                    &[]
                };
                if !static_args.is_empty() {
                    self.check_const_callable_ensures_for_signature(sig_handle, static_args, span);
                }
            }
        }
        self.check_signature_call(
            handle,
            signature_type,
            generic_owner,
            None,
            argument_handles,
            bindings,
            span,
        )
    }

    fn check_signature_call(
        &mut self,
        _handle: ExpressionHandle,
        signature_type: TypeId,
        generic_owner: Option<u32>,
        receiver: Option<(ExpressionHandle, TypeId)>,
        argument_handles: &[ExpressionHandle],
        mut bindings: Vec<(u32, TypeId)>,
        span: SourceSpan,
    ) -> Option<TypeId> {
        // Unwrap callable type aliases (e.g. `data StepFn<S> = machine(...)`)
        // when calling a field/value of that alias type like `(s.step)(s.state)`.
        let mut signature_type = self.typed.type_pool.peel_references(signature_type);
        if let Some(row) = self.typed.type_pool.row(signature_type)
            && matches!(row.kind, TypeKind::GenericInstance | TypeKind::Data)
            && let Some(alias_sym) = SymbolId::new(row.data_first)
            && let Some(expanded) = self.symbol_type(alias_sym)
            && self.typed.type_pool.kind(expanded) == Some(TypeKind::Machine)
        {
            if row.kind == TypeKind::GenericInstance {
                let alias_args = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                    .to_vec();
                let alias_bindings =
                    generic_bindings_for_owner(&self.generic_params, row.data_first, &alias_args);
                bindings.extend(alias_bindings);
            }
            signature_type = expanded;
        }
        let Some(signature_row) = self.typed.type_pool.row(signature_type) else {
            self.record_refusal(
                TypeRefusalKind::NotCallable,
                span,
                None,
                Some(signature_type),
            );
            return None;
        };
        if signature_row.kind != TypeKind::Machine {
            self.record_refusal(
                TypeRefusalKind::NotCallable,
                span,
                None,
                Some(signature_type),
            );
            return None;
        }
        let parameter_raw_types: Vec<u32> = self
            .typed
            .type_pool
            .arguments_slice(signature_row.data_first, signature_row.data_second)
            .to_vec();
        let total_supplied = argument_handles.len() + usize::from(receiver.is_some());
        if total_supplied != parameter_raw_types.len() {
            self.record_refusal(
                TypeRefusalKind::ArityMismatch,
                span,
                None,
                Some(signature_type),
            );
        }

        let arg_offset = if let Some((recv_handle, recv_ty)) = receiver {
            if let Some(raw_formal) = parameter_raw_types.first().copied().and_then(TypeId::new) {
                let formal = self.substitute_and_expand_aliases(raw_formal, &bindings, span);
                // Allow auto-borrow (value T passed to @T / @mutable T) in addition to standard coercions.
                let formal_peeled = self.typed.type_pool.peel_references(formal);
                let recv_peeled = self.typed.type_pool.peel_references(recv_ty);
                let both_refs = self.typed.type_pool.kind(recv_ty) == Some(TypeKind::Reference)
                    && self.typed.type_pool.kind(formal) == Some(TypeKind::Reference);
                if formal != recv_ty && (formal_peeled != recv_peeled || both_refs) {
                    let _ = self.apply_expected_type(recv_handle, formal, recv_ty);
                }
            }
            1usize
        } else {
            0usize
        };

        let has_generic_params = generic_owner.is_some_and(|owner| {
            self.generic_params
                .iter()
                .any(|entry| entry.owner_symbol == owner && !entry.is_const)
        });

        for (index, &argument_handle) in argument_handles.iter().enumerate() {
            let raw_formal = parameter_raw_types
                .get(index + arg_offset)
                .copied()
                .and_then(TypeId::new);
            let substituted_formal =
                raw_formal.map(|ty| self.substitute_and_expand_aliases(ty, &bindings, span));

            if has_generic_params {
                // A record literal can only infer the arguments of its nominal owner
                // from the applied formal. Give it that type before recording fields.
                let expected_literal = substituted_formal.filter(|&formal| {
                    matches!(
                        self.ast.expressions.expression(argument_handle),
                        ExpressionNode::StructLiteral(_)
                    ) && self.typed.type_pool.kind(formal) == Some(TypeKind::GenericInstance)
                });
                if let Some(actual_ty) = self.type_expression(argument_handle, expected_literal) {
                    if let (Some(owner), Some(formal_ty)) = (generic_owner, raw_formal) {
                        infer_generic_bindings(
                            &mut self.typed.type_pool,
                            &self.generic_params,
                            owner,
                            formal_ty,
                            actual_ty,
                            &mut bindings,
                        );
                    }
                    if let Some(formal_ty) = raw_formal {
                        let expected =
                            self.substitute_and_expand_aliases(formal_ty, &bindings, span);
                        if self.typed.type_pool.kind(expected) != Some(TypeKind::GenericParam) {
                            let _ = self.apply_at_destination(
                                argument_handle,
                                expected,
                                actual_ty,
                                Destination::Argument,
                            );
                        }
                    }
                }
            } else {
                let _ = self.type_at_destination(
                    argument_handle,
                    substituted_formal,
                    Destination::Argument,
                );
            }
        }

        let raw_return = TypeId::new(signature_row.data_third)?;
        Some(self.substitute_and_expand_aliases(raw_return, &bindings, span))
    }

    fn type_binary_expression(
        &mut self,
        left_handle: ExpressionHandle,
        operator: BinaryOperator,
        right_handle: ExpressionHandle,
        span: SourceSpan,
    ) -> Option<TypeId> {
        match operator {
            BinaryOperator::And | BinaryOperator::Or => {
                self.check_bool_condition(left_handle);
                self.check_bool_condition(right_handle);
                Some(TypeId::BOOL)
            }
            BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => {
                let left_type = self.type_expression(left_handle, None)?;
                let right_type = self.type_expression(right_handle, None)?;
                if let Some(unified) = self.unify_binary_types(left_type, right_type) {
                    let _ = self.apply_expected_type(left_handle, unified, left_type);
                    let _ = self.apply_expected_type(right_handle, unified, right_type);
                    Some(TypeId::BOOL)
                } else if self.is_generic_parameter_type(left_type)
                    || self.is_generic_parameter_type(right_type)
                    || (self.typed.type_pool.is_integer(left_type)
                        && self.typed.type_pool.is_integer(right_type))
                    || (left_type == TypeId::STR && self.is_shared_u8_slice(right_type))
                    || (right_type == TypeId::STR && self.is_shared_u8_slice(left_type))
                    || (matches!(operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
                        && self.typed.type_pool.peel_references(left_type)
                            == self.typed.type_pool.peel_references(right_type))
                {
                    Some(TypeId::BOOL)
                } else {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(left_type),
                        Some(right_type),
                    );
                    None
                }
            }
            BinaryOperator::Add
            | BinaryOperator::Subtract
            | BinaryOperator::Multiply
            | BinaryOperator::Divide
            | BinaryOperator::Modulo
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight => {
                let left_type = self.type_expression(left_handle, None)?;
                let right_type = self.type_expression(right_handle, None)?;
                let is_bitwise = matches!(
                    operator,
                    BinaryOperator::BitwiseAnd
                        | BinaryOperator::BitwiseOr
                        | BinaryOperator::BitwiseXor
                        | BinaryOperator::ShiftLeft
                        | BinaryOperator::ShiftRight
                );
                let valid_operand = |pool: &typed_trees::side_table::TypePool, ty: TypeId| {
                    if pool
                        .row(ty)
                        .is_some_and(|row| row.kind == TypeKind::GenericParam)
                    {
                        true
                    } else if is_bitwise {
                        pool.is_integer(ty)
                    } else {
                        pool.is_numeric(ty)
                    }
                };
                if !valid_operand(&self.typed.type_pool, left_type)
                    || !valid_operand(&self.typed.type_pool, right_type)
                {
                    self.record_refusal(
                        TypeRefusalKind::InvalidOperator,
                        span,
                        Some(left_type),
                        Some(right_type),
                    );
                    return None;
                }
                if matches!(
                    operator,
                    BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
                ) {
                    return Some(left_type);
                }
                if left_type == TypeId::ADDRESS && right_type == TypeId::ADDRESS {
                    if matches!(operator, BinaryOperator::Subtract) {
                        return Some(TypeId::U64);
                    }
                    self.record_refusal(
                        TypeRefusalKind::InvalidOperator,
                        span,
                        Some(left_type),
                        Some(right_type),
                    );
                    return None;
                }
                if matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract)
                    && left_type == TypeId::ADDRESS
                    && right_type == TypeId::U64
                {
                    return Some(TypeId::ADDRESS);
                }
                if let Some(unified) = self.unify_binary_types(left_type, right_type) {
                    let _ = self.apply_expected_type(left_handle, unified, left_type);
                    let _ = self.apply_expected_type(right_handle, unified, right_type);
                    Some(unified)
                } else if self.is_generic_parameter_type(left_type) {
                    Some(left_type)
                } else if self.is_generic_parameter_type(right_type) {
                    Some(right_type)
                } else {
                    self.record_refusal(
                        TypeRefusalKind::TypeMismatch,
                        span,
                        Some(left_type),
                        Some(right_type),
                    );
                    None
                }
            }
        }
    }
}
