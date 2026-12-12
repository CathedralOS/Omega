/*
    Declaration-owned dependency discovery before provisional values exist.

    A static callable has two independent dependencies: its authored binder is
    the call's logical selection, and its explicit operand supplies the body
    that specialization may execute. Retain both without treating an abstract
    binder as an ordinary body or granting execution from source readiness.
*/

use crate::source_resolved::types::TypeReference;
use crate::source_resolved::{
    SymbolResolvedTrees,
    expression::{ExpressionHandle, ExpressionNode},
};
use crate::tables::body_expressions;
use arena::Handle;
use source_text::SourceSpan;
use std::hash::{Hash, Hasher};
use std::iter::once;
use symbols::{SymbolHandle, SymbolKind};

#[inline]
fn sym_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

#[inline]
fn span_key(span: SourceSpan) -> (usize, usize, usize) {
    (span.source_id.0, span.span.start, span.span.end)
}

struct FnvHasher(u64);

impl FnvHasher {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0100_0000_01b3;

    #[inline]
    fn hash_of<K: Hash>(key: &K) -> u64 {
        let mut hasher = Self(Self::OFFSET);
        key.hash(&mut hasher);
        hasher.0
    }
}

impl Hasher for FnvHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 ^= u64::from(byte);
            self.0 = self.0.wrapping_mul(Self::PRIME);
        }
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

/// Flat open-addressed hash-cached set for O(1) visited/dedup checks.
struct FlatKeySet<K> {
    keys: Vec<(u64, K)>,
    slots: Vec<u32>,
}

impl<K> Default for FlatKeySet<K> {
    fn default() -> Self {
        Self {
            keys: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<K: Eq + Hash> FlatKeySet<K> {
    const EMPTY: u32 = u32::MAX;

    fn with_capacity(capacity: usize) -> Self {
        if capacity == 0 {
            return Self::default();
        }
        let slot_count = (capacity * 2).next_power_of_two().max(8);
        Self {
            keys: Vec::with_capacity(capacity),
            slots: vec![Self::EMPTY; slot_count],
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    fn grow(&mut self) {
        let new_len = (self.slots.len() * 2).max(8);
        let mask = new_len - 1;
        let mut new_slots = vec![Self::EMPTY; new_len];
        for (index, &(hash, _)) in self.keys.iter().enumerate() {
            let mut slot = (hash as usize) & mask;
            while new_slots[slot] != Self::EMPTY {
                slot = (slot + 1) & mask;
            }
            new_slots[slot] = index as u32;
        }
        self.slots = new_slots;
    }

    fn contains(&self, key: &K) -> bool {
        if self.slots.is_empty() {
            return false;
        }
        let hash = FnvHasher::hash_of(key);
        let mask = self.slots.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.slots[slot];
            if entry == Self::EMPTY {
                return false;
            }
            let (stored_hash, stored_key) = &self.keys[entry as usize];
            if *stored_hash == hash && stored_key == key {
                return true;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn insert(&mut self, key: K) -> bool {
        if (self.keys.len() + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let hash = FnvHasher::hash_of(&key);
        let mask = self.slots.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.slots[slot];
            if entry == Self::EMPTY {
                let index = self.keys.len() as u32;
                self.keys.push((hash, key));
                self.slots[slot] = index;
                return true;
            }
            let (stored_hash, stored_key) = &self.keys[entry as usize];
            if *stored_hash == hash && *stored_key == key {
                return false;
            }
            slot = (slot + 1) & mask;
        }
    }
}

#[derive(Default)]
struct OrderedSymbolSet {
    order: Vec<SymbolHandle>,
    slots: Vec<SymbolHandle>,
}

impl OrderedSymbolSet {
    fn contains(&self, symbol: SymbolHandle) -> bool {
        symbol.is_valid()
            && self
                .slots
                .get(symbol.arena_index() as usize)
                .is_some_and(|recorded| *recorded == symbol)
    }

    fn insert(&mut self, symbol: SymbolHandle) -> bool {
        if !symbol.is_valid() {
            return false;
        }
        let slot = symbol.arena_index() as usize;
        if self.slots.len() <= slot {
            self.slots.resize(slot + 1, SymbolHandle::invalid());
        }
        if self.slots[slot] == symbol {
            return false;
        }
        self.slots[slot] = symbol;
        self.order.push(symbol);
        true
    }

    fn iter(&self) -> std::slice::Iter<'_, SymbolHandle> {
        self.order.iter()
    }

    fn into_vec(self) -> Vec<SymbolHandle> {
        self.order
    }
}

struct UniqueSymbolIndex<'program, T> {
    rows: Vec<((u32, u32), Result<&'program T, ()>)>,
}

impl<'program, T> UniqueSymbolIndex<'program, T> {
    fn get(&self, key: (u32, u32)) -> Option<Result<&'program T, ()>> {
        self.rows
            .binary_search_by_key(&key, |(existing, _)| *existing)
            .ok()
            .map(|index| self.rows[index].1)
    }
}

fn build_unique_index<'program, T>(
    capacity: usize,
    items: impl Iterator<Item = &'program T>,
    symbol_of: impl Fn(&T) -> SymbolHandle,
) -> UniqueSymbolIndex<'program, T> {
    let mut rows = Vec::with_capacity(capacity);
    for item in items {
        rows.push((sym_key(symbol_of(item)), Ok(item)));
    }
    if rows.len() > 1 && !rows.is_sorted_by_key(|(key, _)| *key) {
        rows.sort_unstable_by_key(|(key, _)| *key);
    }
    let mut write = 0usize;
    for read in 0..rows.len() {
        let entry = rows[read];
        if write > 0 && rows[write - 1].0 == entry.0 {
            rows[write - 1].1 = Err(());
        } else {
            rows[write] = entry;
            write += 1;
        }
    }
    rows.truncate(write);
    UniqueSymbolIndex { rows }
}

mod traversal;
mod types;

/*
    Declaration preparation may visit every owned implementation member. An
    authored invocation closure stops at its logical bound until realization.
*/
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum DependencyPurpose {
    Authored,
    DeclarationReadiness,
}

/*
    Exact source occurrence/declaration pairs. Body dependencies are retained
    even when execution later selects another branch.
*/
#[derive(Debug, Default)]
pub struct ConstInitializerDependencies {
    /* A selected layout observation remains symbolic until target closure. */
    pub pending_target_observation: bool,
    /*
        Scoped overload choices still owed by ordinary typed call selection.
        Candidate availability contributes no selected-body constant dependency.
    */
    pub pending_calls: Vec<(SourceSpan, Vec<SourceSpan>)>,
    pub constants: Vec<(SourceSpan, SourceSpan)>,
    pub calls: Vec<(SourceSpan, SourceSpan)>,
    pub initializer_operators: Vec<SourceSpan>,
    /* Exact authored owners whose type applications belong to this dependency closure. */
    pub normalization_owners: Vec<SourceSpan>,
    pub(crate) call_targets: Vec<AuthoredCallDependency>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct AuthoredCallDependency {
    pub reference: SourceSpan,
    pub declaration: SourceSpan,
    pub target: SymbolHandle,
}

/*
    Exact machine roots and their resolved call dependencies. A deferred body
    terminates traversal: complete `deferred_machines` and collect again before
    treating `machines` as the complete execution roster. This is body demand,
    not permission to execute or evidence of checked call selection.
*/
#[derive(Debug, Default)]
pub struct ResolvedMachineBodyDemand {
    #[allow(dead_code)]
    pub machines: Vec<SymbolHandle>,
    pub deferred_machines: Vec<SymbolHandle>,
    pub traits: Vec<SymbolHandle>,
    pub type_declarations: Vec<SymbolHandle>,
}

pub(crate) fn collect_machine_body_demand(
    program: &SymbolResolvedTrees,
    machine_roots: &[SymbolHandle],
    expression_roots: &[ExpressionHandle],
    selections: Option<&crate::source_resolved::AuthoredDeclarationSelections>,
) -> Result<ResolvedMachineBodyDemand, String> {
    let initializer_expressions: WorkSet<ExpressionNode> = expression_roots
        .iter()
        .copied()
        .map(DependencyWork::unscoped)
        .collect();
    let types = if expression_roots.is_empty() {
        Vec::new()
    } else {
        program
            .const_declarations
            .iter()
            .filter(|declaration| {
                let initializer = if declaration.authored_initializer.is_valid() {
                    declaration.authored_initializer
                } else {
                    declaration.initializer
                };
                initializer_expressions.contains(&DependencyWork::unscoped(initializer))
            })
            .filter_map(|declaration| {
                declaration
                    .declared_type
                    .as_ref()
                    .map(DependencyWork::unscoped)
            })
            .collect()
    };
    let mut collector = Collector {
        selections,
        machines: machine_roots.iter().rev().copied().collect(),
        expressions: expression_roots
            .iter()
            .rev()
            .copied()
            .map(DependencyWork::unscoped)
            .collect(),
        initializer_expressions,
        types,
        deferred_machines: Some(Vec::new()),
        purpose: DependencyPurpose::DeclarationReadiness,
        ..Collector::new(program)
    };
    collector.collect()?;
    // An available implementation is another root of this same readiness walk.
    // Keep its visited declarations and scoped expressions when following the
    // next root, so shared callees are traversed only once.
    let mut pending = std::mem::take(&mut collector.available_machines);
    while let Some(machine) = pending.pop() {
        if !collector.visited_machines.contains(machine) {
            collector.machines.push(machine);
            collector.collect()?;
            pending.append(&mut collector.available_machines);
        }
    }
    Ok(ResolvedMachineBodyDemand {
        machines: collector.visited_machines.into_vec(),
        deferred_machines: collector.deferred_machines.unwrap_or_default(),
        traits: collector.visited_traits.into_vec(),
        type_declarations: collector.visited_type_declarations.into_vec(),
    })
}

/*
    A declaration's destination participates in readiness independently of the
    expression leaves. In particular an empty/literal array still demands its
    exact extent before its value can be encoded or selected by another job.
*/
pub(crate) fn collect_declaration(
    program: &SymbolResolvedTrees,
    root: ExpressionHandle,
    destination: Option<&TypeReference>,
    purpose: DependencyPurpose,
    retained_base: Option<&SymbolResolvedTrees>,
    selected_calls: Option<&[(SourceSpan, SourceSpan)]>,
) -> Result<ConstInitializerDependencies, String> {
    let mut collector = Collector {
        expressions: vec![DependencyWork::unscoped(root)],
        initializer_expressions: once(DependencyWork::unscoped(root)).collect(),
        selected_calls,
        types: destination
            .map(DependencyWork::unscoped)
            .into_iter()
            .collect(),
        purpose,
        ..Collector::new(program)
    };
    collector.collect()?;
    let mut seen_normalization_owners = FlatKeySet::default();
    for symbol in collector
        .visited_machines
        .iter()
        .chain(&collector.available_machines)
        .chain(collector.visited_type_declarations.iter())
        .chain(collector.expanded_constants.iter())
    {
        let declaration = collector.program.symbols.get(*symbol);
        let namespace = if declaration.kind == SymbolKind::Machine {
            crate::names::owned_conformance_namespace(collector.program, *symbol)?
        } else {
            SymbolHandle::invalid()
        };
        let owner = if namespace.is_valid() {
            namespace
        } else {
            *symbol
        };
        if retained_base.is_some_and(|base| {
            base.symbols.symbols().nodes().is_valid(owner)
                && base.symbols.symbol_source_is_selected(owner)
        }) {
            continue;
        }
        let source = collector
            .program
            .symbols
            .symbol_source_span(owner)
            .ok_or("initializer normalization owner lost its declaration source")?;
        if seen_normalization_owners.insert(span_key(source)) {
            collector.dependencies.normalization_owners.push(source);
        }
    }

    Ok(collector.dependencies)
}

/*
    Bind constant-initializer calls through a named implementation
    to its public requirement before authored-selection recording. Every copy
    of those source tokens is bound too: selection finalization groups copies
    by token, and one unresolved copy keeps a late call selection. The private
    realization supplies body demand separately, just as for machine-body calls.
*/
pub(crate) fn bind_named_implementation_const_calls(
    program: &mut SymbolResolvedTrees,
    roots: &[ExpressionHandle],
) -> Result<(), String> {
    let mut spans = FlatKeySet::default();
    collect_call_target_spans(program, roots, &mut spans);
    if spans.is_empty() {
        return Ok(());
    }
    let mut routing =
        crate::selections::conformance_blocks::ProvisionalBodyCallRouting::new(program);
    let mut targets = Vec::new();
    let table = body_expressions(program);
    for (expression, node) in table.iter_expressions() {
        let ExpressionNode::Call(call) = node else {
            continue;
        };
        if !spans.contains(&span_key(call.target.source_span())) {
            continue;
        }
        let receiver_symbol = table
            .name_path_node(call.receiver)
            .map_or_else(SymbolHandle::invalid, |path| path.symbol);
        let Some(binding) = routing.named_binding(
            &crate::selections::body_calls::CallSite {
                receiver_symbol,
                target_symbol: call.target_symbol,
                member: &call.target,
                requirement_application: call.requirement_application,
                local_receiver: !call.receiver.is_valid(),
                argument_count: table.expression_handles(call.arguments).len(),
            },
            &call.machine_arguments,
        )?
        else {
            continue;
        };
        targets.push((expression, binding.original));
    }
    drop(routing);
    for (expression, requirement) in targets {
        let ExpressionNode::Call(call) =
            program.tables.bodies.expressions.expression_mut(expression)
        else {
            continue;
        };
        call.target_symbol = requirement;
    }
    Ok(())
}

fn collect_call_target_spans(
    program: &SymbolResolvedTrees,
    roots: &[ExpressionHandle],
    spans: &mut FlatKeySet<(usize, usize, usize)>,
) {
    let table = body_expressions(program);
    let mut pending = roots.to_vec();
    let mut visited = arena::HandleSet::new();
    while let Some(expression) = pending.pop() {
        if !expression.is_valid() || !visited.insert(expression) {
            continue;
        }
        if !table.expression_is_valid(expression) {
            continue;
        }
        let node = table.expression(expression);
        if let ExpressionNode::Call(call) = node {
            spans.insert(span_key(call.target.source_span()));
        }
        table.visit_children(node, |child| pending.push(child));
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DependencyWork<Value> {
    value: Value,
    /*
        Default bodies can share source nodes across distinct realizations.
        Their queued work and visited keys must keep each row's exact owner.
    */
    lexical_owner: SymbolHandle,
}

impl<Value> DependencyWork<Value> {
    fn unscoped(value: Value) -> Self {
        Self {
            value,
            lexical_owner: SymbolHandle::invalid(),
        }
    }
}

/*
    Work the collector has already classified or visited. The worklist asks
    these questions once or more for every node it pops, so membership uses
    an open-addressed hash-cached table keyed by handle and owner.
*/
struct WorkSet<Node> {
    rows: FlatKeySet<(u32, u32, u32, u32)>,
    _marker: std::marker::PhantomData<Node>,
}

impl<Node> Default for WorkSet<Node> {
    fn default() -> Self {
        Self {
            rows: FlatKeySet::default(),
            _marker: std::marker::PhantomData,
        }
    }
}

impl<Node> WorkSet<Node> {
    #[inline]
    fn key(work: &DependencyWork<Handle<Node>>) -> (u32, u32, u32, u32) {
        (
            work.value.arena_index(),
            work.value.generation(),
            work.lexical_owner.arena_index(),
            work.lexical_owner.generation(),
        )
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    #[inline]
    fn contains(&self, work: &DependencyWork<Handle<Node>>) -> bool {
        self.rows.contains(&Self::key(work))
    }

    #[inline]
    fn insert(&mut self, work: DependencyWork<Handle<Node>>) -> bool {
        self.rows.insert(Self::key(&work))
    }
}

impl<Node> FromIterator<DependencyWork<Handle<Node>>> for WorkSet<Node> {
    fn from_iter<Rows: IntoIterator<Item = DependencyWork<Handle<Node>>>>(rows: Rows) -> Self {
        let iter = rows.into_iter();
        let mut set = Self {
            rows: FlatKeySet::with_capacity(iter.size_hint().0),
            _marker: std::marker::PhantomData,
        };
        for work in iter {
            set.insert(work);
        }
        set
    }
}

struct Collector<'program, 'selection> {
    program: &'program SymbolResolvedTrees,
    body_call_routing: crate::selections::conformance_blocks::ProvisionalBodyCallRouting<'program>,
    dependencies: ConstInitializerDependencies,
    expressions: Vec<DependencyWork<ExpressionHandle>>,
    lexical_owner: SymbolHandle,
    /*
        Exact expression-tree membership, independent of diagnostic spans.
        Machine bodies and declaration type work enter their separate queues;
        following a call does not make its body an initializer expression.
    */
    initializer_expressions: WorkSet<ExpressionNode>,
    machines: Vec<SymbolHandle>,
    available_machines: Vec<SymbolHandle>,
    types: Vec<DependencyWork<&'program TypeReference>>,
    visited_type_children: WorkSet<TypeReference>,
    visited_type_declarations: OrderedSymbolSet,
    visited_traits: OrderedSymbolSet,
    expanded_constants: OrderedSymbolSet,
    visited_expressions: WorkSet<ExpressionNode>,
    visited_initializer_expressions: WorkSet<ExpressionNode>,
    visited_machines: OrderedSymbolSet,
    seen_constants: FlatKeySet<((usize, usize, usize), (usize, usize, usize))>,
    seen_calls: FlatKeySet<((usize, usize, usize), (usize, usize, usize))>,
    seen_call_targets: FlatKeySet<((usize, usize, usize), (usize, usize, usize), (u32, u32))>,
    machine_index: Option<UniqueSymbolIndex<'program, crate::source_resolved::machine::Machine>>,
    const_index:
        Option<UniqueSymbolIndex<'program, crate::source_resolved::constant::ConstDeclaration>>,
    data_index: Option<UniqueSymbolIndex<'program, crate::source_resolved::data::DataDefinition>>,
    trait_requirements: Option<Vec<((u32, u32), (u32, u32))>>,
    /*
        Only a retained-body owner can request an incomplete dependency frontier.
        Ordinary initializer collection requires every reached body to exist.
    */
    deferred_machines: Option<Vec<SymbolHandle>>,
    follow_dependencies: bool,
    purpose: DependencyPurpose,
    /*
        Typed choices disambiguate unresolved overload families. Readiness can
        also visit independently selected member bodies absent from that hint.
        Final normalization compares the complete reconstructed source roster.
    */
    selected_calls: Option<&'selection [(SourceSpan, SourceSpan)]>,
    selections: Option<&'selection crate::source_resolved::AuthoredDeclarationSelections>,
}

impl<'program, 'selection> Collector<'program, 'selection> {
    fn new(program: &'program SymbolResolvedTrees) -> Self {
        Self {
            program,
            body_call_routing:
                crate::selections::conformance_blocks::ProvisionalBodyCallRouting::new(program),
            dependencies: ConstInitializerDependencies::default(),
            expressions: Vec::new(),
            lexical_owner: SymbolHandle::invalid(),
            initializer_expressions: WorkSet::default(),
            machines: Vec::new(),
            available_machines: Vec::new(),
            types: Vec::new(),
            visited_type_children: WorkSet::default(),
            visited_type_declarations: OrderedSymbolSet::default(),
            visited_traits: OrderedSymbolSet::default(),
            expanded_constants: OrderedSymbolSet::default(),
            visited_expressions: WorkSet::default(),
            visited_initializer_expressions: WorkSet::default(),
            visited_machines: OrderedSymbolSet::default(),
            seen_constants: FlatKeySet::default(),
            seen_calls: FlatKeySet::default(),
            seen_call_targets: FlatKeySet::default(),
            machine_index: None,
            const_index: None,
            data_index: None,
            trait_requirements: None,
            deferred_machines: None,
            follow_dependencies: true,
            purpose: DependencyPurpose::Authored,
            selected_calls: None,
            selections: None,
        }
    }

    fn lookup_const(
        &mut self,
        symbol: SymbolHandle,
    ) -> Result<&'program crate::source_resolved::constant::ConstDeclaration, String> {
        let arena = &self.program.const_declarations;
        if arena.len() > 16 {
            let index = self
                .const_index
                .get_or_insert_with(|| build_unique_index(arena.len(), arena.iter(), |d| d.symbol));
            return match index.get(sym_key(symbol)) {
                Some(Ok(decl)) => Ok(decl),
                Some(Err(())) => {
                    Err("constant dependency has ambiguous declaration custody".to_owned())
                }
                None => Err("constant dependency lost its retained declaration".to_owned()),
            };
        }
        let mut declarations = arena.iter().filter(|d| d.symbol == symbol);
        let declaration = declarations
            .next()
            .ok_or("constant dependency lost its retained declaration")?;
        if declarations.next().is_some() {
            return Err("constant dependency has ambiguous declaration custody".to_owned());
        }
        Ok(declaration)
    }

    fn lookup_data(
        &mut self,
        symbol: SymbolHandle,
    ) -> Result<&'program crate::source_resolved::data::DataDefinition, String> {
        let arena = &self.program.data_definitions;
        if arena.len() > 16 {
            let index = self
                .data_index
                .get_or_insert_with(|| build_unique_index(arena.len(), arena.iter(), |d| d.symbol));
            return match index.get(sym_key(symbol)) {
                Some(Ok(def)) => Ok(def),
                Some(Err(())) => {
                    Err("constant dependency has ambiguous data declaration custody".to_owned())
                }
                None => Err("constant dependency lost its selected data declaration".to_owned()),
            };
        }
        let mut definitions = arena.iter().filter(|d| d.symbol == symbol);
        let definition = definitions
            .next()
            .ok_or("constant dependency lost its selected data declaration")?;
        if definitions.next().is_some() {
            return Err("constant dependency has ambiguous data declaration custody".to_owned());
        }
        Ok(definition)
    }

    fn lookup_machine(
        &mut self,
        symbol: SymbolHandle,
        missing_err: &'static str,
        ambiguous_err: &'static str,
    ) -> Result<&'program crate::source_resolved::machine::Machine, String> {
        let arena = &self.program.machines;
        if arena.len() > 16 {
            let index = self
                .machine_index
                .get_or_insert_with(|| build_unique_index(arena.len(), arena.iter(), |m| m.symbol));
            return match index.get(sym_key(symbol)) {
                Some(Ok(machine)) => Ok(machine),
                Some(Err(())) => Err(ambiguous_err.to_owned()),
                None => Err(missing_err.to_owned()),
            };
        }
        let mut machines = arena.iter().filter(|m| m.symbol == symbol);
        let machine = machines.next().ok_or(missing_err)?;
        if machines.next().is_some() {
            return Err(ambiguous_err.to_owned());
        }
        Ok(machine)
    }

    fn is_trait_requirement(&mut self, parent: SymbolHandle, target: SymbolHandle) -> bool {
        let arena = &self.program.traits;
        if arena.len() > 16 {
            let program = self.program;
            let set = self.trait_requirements.get_or_insert_with(|| {
                let mut rows = Vec::new();
                for def in arena.iter() {
                    let parent_key = sym_key(def.symbol);
                    for req in program.trait_machine_signatures(def.machines) {
                        rows.push((parent_key, sym_key(req.symbol)));
                    }
                }
                if rows.len() > 1 && !rows.is_sorted() {
                    rows.sort_unstable();
                }
                rows.dedup();
                rows
            });
            return set
                .binary_search(&(sym_key(parent), sym_key(target)))
                .is_ok();
        }
        arena.iter().any(|definition| {
            definition.symbol == parent
                && self
                    .program
                    .trait_machine_signatures(definition.machines)
                    .iter()
                    .any(|requirement| requirement.symbol == target)
        })
    }

    fn expression_work(&self, value: ExpressionHandle) -> DependencyWork<ExpressionHandle> {
        DependencyWork {
            value,
            lexical_owner: self.lexical_owner,
        }
    }

    // An absent operand, such as the subject of a subjectless `match` or a
    // positional pattern's `_` and `..`, is the invalid handle and names no
    // dependency. A valid handle the table no longer holds is still refused
    // as stale when it is visited.
    fn queue_expression(&mut self, value: ExpressionHandle) {
        if value.is_valid() {
            self.expressions.push(DependencyWork {
                value,
                lexical_owner: self.lexical_owner,
            });
        }
    }

    fn queue_expressions(&mut self, values: impl IntoIterator<Item = ExpressionHandle>) {
        let lexical_owner = self.lexical_owner;
        self.expressions.extend(
            values
                .into_iter()
                .filter(|value| value.is_valid())
                .map(|value| DependencyWork {
                    value,
                    lexical_owner,
                }),
        );
    }

    fn queue_type(&mut self, value: &'program TypeReference) {
        self.types.push(DependencyWork {
            value,
            lexical_owner: self.lexical_owner,
        });
    }

    fn queue_types(&mut self, values: impl IntoIterator<Item = &'program TypeReference>) {
        let lexical_owner = self.lexical_owner;
        self.types
            .extend(values.into_iter().map(|value| DependencyWork {
                value,
                lexical_owner,
            }));
    }
}
