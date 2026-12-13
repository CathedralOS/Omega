//! Declaration selection sets, computation dependencies, and constant uses.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct DeclarationSelection {
    excluded: bool,
    symbols: Vec<SymbolHandle>,
}

impl Default for DeclarationSelection {
    fn default() -> Self {
        Self::all()
    }
}

impl DeclarationSelection {
    pub fn all() -> Self {
        Self {
            excluded: true,
            symbols: Vec::new(),
        }
    }

    pub fn contains(&self, symbol: SymbolHandle) -> bool {
        self.symbols
            .binary_search_by_key(&(symbol.arena_index(), symbol.generation()), |symbol| {
                (symbol.arena_index(), symbol.generation())
            })
            .is_ok()
            != self.excluded
    }

    /// The exact finite roster, when this filter names declarations instead
    /// of excluding them. Consumers must not turn an exclusion into roots.
    pub fn explicit_symbols(&self) -> Option<&[SymbolHandle]> {
        (!self.excluded).then_some(self.symbols.as_slice())
    }

    pub fn from_program(program: &TypedTrees) -> Self {
        Self::from_symbols(collect_program_declarations(program))
    }

    /// A requested computation also needs the declarations its source uses.
    /// Derived reports retain custody but do not request another evaluation.
    /// `dependencies` must be built from `program` as it is now.
    pub fn from_computation_roots(
        program: &TypedTrees,
        dependencies: &ComputationDependencyRows,
        roots: impl IntoIterator<Item = SymbolHandle>,
    ) -> Result<Self, &'static str> {
        Self::from_supplied_computation_roots(program, dependencies, roots, &[])
    }

    /// A call of a generic boundary method also executes its selected provider
    /// at that call's static arguments. Follow that body only when the closed
    /// public requirement is reached and this deployment supplies the method.
    pub fn from_supplied_computation_roots(
        program: &TypedTrees,
        dependencies: &ComputationDependencyRows,
        roots: impl IntoIterator<Item = SymbolHandle>,
        supplied_methods: &[(SymbolHandle, SymbolHandle)],
    ) -> Result<Self, &'static str> {
        let calls = collect_supplied_method_calls(program, supplied_methods)?;
        let mut visited = vec![false; dependencies.len()];
        let mut pending = roots.into_iter().collect::<Vec<_>>();
        let mut declarations = Vec::new();
        while let Some(symbol) = pending.pop() {
            if !program.symbols.symbols().nodes().is_valid(symbol) {
                return Err("computation demand contains a stale source declaration");
            }
            let symbol = program.refusal_declaration(symbol);
            if !program.symbols.symbols().nodes().is_valid(symbol) {
                return Err("computation demand lost its owning declaration");
            }
            if let Some(index) = dependencies.slot_index(symbol) {
                if std::mem::replace(&mut visited[index], true) {
                    continue;
                }
                declarations.push(symbol);
                let (edges, only_described) = dependencies.row_at(program, index);
                enqueue_dependency_edges(edges, only_described, &mut declarations, &mut pending);
            } else {
                declarations.push(symbol);
            }
            if !calls.is_empty() {
                let start = calls.partition_point(|(requirement, _)| {
                    constant_key(*requirement) < constant_key(symbol)
                });
                pending.extend(
                    calls[start..]
                        .iter()
                        .take_while(|(requirement, _)| *requirement == symbol)
                        .map(|(_, instance)| *instance),
                );
            }
        }
        Ok(Self::from_symbols(declarations))
    }

    pub fn from_symbols(symbols: impl IntoIterator<Item = SymbolHandle>) -> Self {
        let mut symbols = symbols.into_iter().collect::<Vec<_>>();
        if symbols.len() > 1 {
            if !symbols.is_sorted_by_key(|symbol| constant_key(*symbol)) {
                symbols.sort_unstable_by_key(|symbol| constant_key(*symbol));
            }
            symbols.dedup();
        }
        Self {
            excluded: false,
            symbols,
        }
    }

    pub fn intersect(&self, other: &Self) -> Self {
        match (self.excluded, other.excluded) {
            (true, true) => Self {
                excluded: true,
                symbols: sorted_symbol_union(&self.symbols, &other.symbols),
            },
            (true, false) => Self {
                excluded: false,
                symbols: sorted_symbol_difference(&other.symbols, &self.symbols),
            },
            (false, true) => Self {
                excluded: false,
                symbols: sorted_symbol_difference(&self.symbols, &other.symbols),
            },
            (false, false) => Self {
                excluded: false,
                symbols: sorted_symbol_intersection(&self.symbols, &other.symbols),
            },
        }
    }

    pub fn excluding(&self, other: &Self) -> Self {
        match (self.excluded, other.excluded) {
            (true, true) => Self {
                excluded: false,
                symbols: sorted_symbol_difference(&other.symbols, &self.symbols),
            },
            (false, true) => Self {
                excluded: false,
                symbols: sorted_symbol_intersection(&self.symbols, &other.symbols),
            },
            (true, false) => Self {
                excluded: true,
                symbols: sorted_symbol_union(&self.symbols, &other.symbols),
            },
            (false, false) => Self {
                excluded: false,
                symbols: sorted_symbol_difference(&self.symbols, &other.symbols),
            },
        }
    }

    pub fn include(&mut self, symbol: SymbolHandle) {
        let key = constant_key(symbol);
        if !self.excluded
            && let Some(&last) = self.symbols.last()
        {
            match constant_key(last).cmp(&key) {
                std::cmp::Ordering::Less => {
                    self.symbols.push(symbol);
                    return;
                }
                std::cmp::Ordering::Equal => return,
                std::cmp::Ordering::Greater => {}
            }
        }
        let position = self
            .symbols
            .binary_search_by_key(&key, |symbol| constant_key(*symbol));
        match (self.excluded, position) {
            (false, Err(position)) => self.symbols.insert(position, symbol),
            (true, Ok(position)) => {
                self.symbols.remove(position);
            }
            _ => {}
        }
    }
}

const SUPPLIED_METHOD_INLINE_LIMIT: usize = 8;

enum SuppliedMethodIndex<'a> {
    Inline(&'a [(SymbolHandle, SymbolHandle)]),
    Sorted(Vec<((u32, u32), (u32, u32))>),
}

impl<'a> SuppliedMethodIndex<'a> {
    fn new(supplied_methods: &'a [(SymbolHandle, SymbolHandle)]) -> Self {
        if supplied_methods.len() <= SUPPLIED_METHOD_INLINE_LIMIT {
            return Self::Inline(supplied_methods);
        }
        let mut by_member: Vec<((u32, u32), (u32, u32))> = supplied_methods
            .iter()
            .map(|&(requirement, member)| (constant_key(member), constant_key(requirement)))
            .collect();
        if !by_member.is_sorted() {
            by_member.sort_unstable();
        }
        by_member.dedup();
        Self::Sorted(by_member)
    }

    fn has_member(&self, member: SymbolHandle) -> bool {
        match self {
            Self::Inline(rows) => rows.iter().any(|&(_, candidate)| candidate == member),
            Self::Sorted(rows) => {
                let target = constant_key(member);
                let position = rows.partition_point(|&(candidate, _)| candidate < target);
                rows.get(position)
                    .is_some_and(|&(candidate, _)| candidate == target)
            }
        }
    }

    fn contains_pair(&self, requirement: SymbolHandle, member: SymbolHandle) -> bool {
        match self {
            Self::Inline(rows) => rows.contains(&(requirement, member)),
            Self::Sorted(rows) => rows
                .binary_search(&(constant_key(member), constant_key(requirement)))
                .is_ok(),
        }
    }
}

fn collect_supplied_method_calls(
    program: &TypedTrees,
    supplied_methods: &[(SymbolHandle, SymbolHandle)],
) -> Result<Vec<(SymbolHandle, SymbolHandle)>, &'static str> {
    if supplied_methods.is_empty() {
        return Ok(Vec::new());
    }
    let method_index = SuppliedMethodIndex::new(supplied_methods);
    let mut calls = Vec::new();
    for receipt in program.machine_specializations.iter() {
        if !method_index.has_member(receipt.template) {
            continue;
        }
        program.specialization_binding_declaration(receipt)?;
        let application = program
            .expression_table
            .static_machine_application(receipt.binding_application);
        if let Some(requirement) =
            program.closed_requirement_application(application.registration_operation)
            && method_index.contains_pair(requirement.template, receipt.template)
        {
            calls.push((requirement.signature.symbol, receipt.instance));
        }
    }
    if calls.len() > 1 && !calls.is_sorted_by_key(|(requirement, _)| constant_key(*requirement)) {
        calls.sort_unstable_by_key(|(requirement, _)| constant_key(*requirement));
    }
    Ok(calls)
}

/// Both `edges` and `only_described` are sorted by `constant_key`.
/// A single two-pointer sweep separates metadata-only reflection dependencies
/// (which contribute their own identity without expanding their body) from
/// executable dependencies in O(E + D), skipping the search entirely when
/// `only_described` is empty.
fn enqueue_dependency_edges(
    edges: &[SymbolHandle],
    only_described: &[SymbolHandle],
    declarations: &mut Vec<SymbolHandle>,
    pending: &mut Vec<SymbolHandle>,
) {
    if only_described.is_empty() {
        for &edge in edges {
            if edge.is_valid() {
                pending.push(edge);
            }
        }
        return;
    }
    let mut described_cursor = 0usize;
    for &edge in edges {
        if !edge.is_valid() {
            continue;
        }
        let edge_key = constant_key(edge);
        while described_cursor < only_described.len()
            && constant_key(only_described[described_cursor]) < edge_key
        {
            described_cursor += 1;
        }
        if described_cursor < only_described.len()
            && constant_key(only_described[described_cursor]) == edge_key
        {
            // A declaration only referenced for metadata reflection
            // contributes its own identity, not its body or signature.
            declarations.push(edge);
            described_cursor += 1;
        } else {
            pending.push(edge);
        }
    }
}

fn sorted_symbol_union(left: &[SymbolHandle], right: &[SymbolHandle]) -> Vec<SymbolHandle> {
    use std::cmp::Ordering;
    if left.is_empty() {
        return right.to_vec();
    }
    if right.is_empty() {
        return left.to_vec();
    }
    let mut out = Vec::with_capacity(left.len() + right.len());
    let (mut i, mut j) = (0, 0);
    while i < left.len() && j < right.len() {
        let l = left[i];
        let r = right[j];
        match constant_key(l).cmp(&constant_key(r)) {
            Ordering::Less => {
                out.push(l);
                i += 1;
            }
            Ordering::Greater => {
                out.push(r);
                j += 1;
            }
            Ordering::Equal => {
                out.push(l);
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&left[i..]);
    out.extend_from_slice(&right[j..]);
    out
}

fn sorted_symbol_intersection(left: &[SymbolHandle], right: &[SymbolHandle]) -> Vec<SymbolHandle> {
    use std::cmp::Ordering;
    if left.is_empty() || right.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(left.len().min(right.len()));
    let (mut i, mut j) = (0, 0);
    while i < left.len() && j < right.len() {
        let l = left[i];
        let r = right[j];
        match constant_key(l).cmp(&constant_key(r)) {
            Ordering::Less => i += 1,
            Ordering::Greater => j += 1,
            Ordering::Equal => {
                out.push(l);
                i += 1;
                j += 1;
            }
        }
    }
    out
}

fn sorted_symbol_difference(left: &[SymbolHandle], right: &[SymbolHandle]) -> Vec<SymbolHandle> {
    use std::cmp::Ordering;
    if left.is_empty() {
        return Vec::new();
    }
    if right.is_empty() {
        return left.to_vec();
    }
    let mut out = Vec::with_capacity(left.len());
    let (mut i, mut j) = (0, 0);
    while i < left.len() && j < right.len() {
        let l = left[i];
        let r = right[j];
        match constant_key(l).cmp(&constant_key(r)) {
            Ordering::Less => {
                out.push(l);
                i += 1;
            }
            Ordering::Greater => j += 1,
            Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&left[i..]);
    out
}

pub fn collect_selected_program_references(
    program: &TypedTrees,
    selection: &DeclarationSelection,
) -> ProgramReferences {
    collect_program_references_with_roles(program, selection, None)
}

/// Source and inferred types used by these declarations, before publication
/// also associates every selected representation with its semantic data.
pub fn selected_storage_type_references(
    program: &TypedTrees,
    selection: &DeclarationSelection,
) -> Vec<TypeReferenceHandle> {
    collect_program_references_from(
        program,
        ReferenceCollector {
            selection: selection.clone(),
            skip_published_data_layouts: true,
            ..Default::default()
        },
    )
    .type_references
}

#[derive(Default)]
pub(super) struct ComputationDependencies {
    rows: Vec<(SymbolHandle, Vec<SymbolHandle>)>,
    descriptions_only: Vec<(SymbolHandle, Vec<SymbolHandle>)>,
    owner: SymbolHandle,
    pub(super) current: ReferenceCollector,
    described_types: crate::source_state::callable_copies::HandleVisitSet<TypeReferenceNode>,
}

impl ComputationDependencies {
    pub(super) fn finish(&mut self) {
        if !self.owner.is_valid() {
            self.current.clear_reuse();
            return;
        }
        self.described_types.clear();
        let mut dependencies = if self.current.descriptor_symbols.is_empty() {
            self.current.symbols.iter().copied().collect::<Vec<_>>()
        } else {
            let mut described: Vec<_> = self
                .current
                .descriptor_symbols
                .difference(&self.current.symbols)
                .copied()
                .collect();
            let mut dependencies = Vec::with_capacity(self.current.symbols.len() + described.len());
            dependencies.extend(self.current.symbols.iter().copied());
            dependencies.extend(described.iter().copied());
            if !described.is_empty() {
                if described.len() > 1
                    && !described.is_sorted_by_key(|symbol| constant_key(*symbol))
                {
                    described.sort_unstable_by_key(|symbol| constant_key(*symbol));
                }
                self.descriptions_only.push((self.owner, described));
            }
            dependencies
        };
        if dependencies.len() > 1 && !dependencies.is_sorted_by_key(|symbol| constant_key(*symbol))
        {
            dependencies.sort_unstable_by_key(|symbol| constant_key(*symbol));
        }
        self.rows.push((self.owner, dependencies));
        self.current.clear_reuse();
    }
}

impl Extend<SymbolHandle> for ComputationDependencies {
    fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: T) {
        self.current.extend(symbols);
    }
}

impl TypedReferences for ComputationDependencies {
    fn described_type(
        &mut self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
        declaration: SymbolHandle,
    ) {
        if !reference.is_valid() {
            return;
        }
        // A type head can occur both as a declaration operand and as a real
        // dependency in the same body. Visiting the former cannot consume
        // the latter's ordinary type-reference visit.
        let head = match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Named { symbol, .. } => Some(*symbol),
            TypeReferenceNode::Generic { base_symbol, .. } => Some(*base_symbol),
            _ => None,
        };
        if head == Some(declaration) {
            if self.described_types.insert(reference) {
                visit_type_reference_with_described_head(program, self, reference, head);
            }
        } else {
            visit_type_reference(program, self, reference);
        }
    }
    fn call_operand(
        &mut self,
        program: &TypedTrees,
        call: StaticArgumentCall<'_>,
        operand: ExpressionHandle,
    ) {
        if crate::source_state::reflection::construction::declaration_query_argument_role(
            program, call,
        ) == StaticArgumentRole::DeclarationDescription
            && let Ok(selected) = program.declaration_operand_from_expression(operand)
        {
            // The path supplies declaration authority. Any computation in its
            // applied arguments still goes through the ordinary type visitor.
            if let Some(path) = program.expression_table.name_path_node(operand) {
                for &symbol in program
                    .expression_table
                    .name_path_member_symbols(path.member_symbols)
                {
                    self.declaration_description_dependency(symbol);
                }
                self.declaration_description_dependency(path.head_symbol);
            }
            visit_described_argument(program, self, &selected);
        } else {
            visit_expression(program, self, operand);
        }
    }
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        self.finish();
        self.owner = symbol;
        true
    }

    fn declaration_description_dependency(&mut self, symbol: SymbolHandle) {
        self.current.declaration_description_dependency(symbol);
    }

    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.current.expression(expression)
    }

    fn type_reference(&mut self, reference: TypeReferenceHandle) -> bool {
        self.current.type_reference(reference)
    }

    fn proof_fact(&mut self, fact: arena::Handle<ProofFact>) -> bool {
        self.current.proof_fact(fact)
    }

    fn mathematical_type(&mut self, ty: MathematicalTypeHandle) -> bool {
        self.current.mathematical_type(ty)
    }
}

/// Each declaration's source computation dependencies in one program, sorted
/// by declaration. Building the rows visits the whole program, so a caller
/// that asks several closure questions of one unchanged program builds them
/// once and passes them to each question.
///
struct ComputedDependencyRow {
    dependencies: Vec<SymbolHandle>,
    descriptions_only: Vec<SymbolHandle>,
}

struct LazyDependencySlot {
    symbol: SymbolHandle,
    units_start: u32,
    units_len: u32,
    computed: std::sync::OnceLock<ComputedDependencyRow>,
}

/// Actual source computation dependencies omit derived receipt/provenance
/// ownership edges. Those edges keep source custody alive but do not request
/// evaluating the owner again.
///
/// Rows are indexed upfront by declaration symbol and computed on demand as
/// reachability traversals visit declarations, avoiding full-program walks of
/// unreached toolchain libraries.
pub struct ComputationDependencyRows {
    sidecars: MachineSidecarIndex,
    units: Vec<declarations::DeclarationUnit>,
    slots: Vec<LazyDependencySlot>,
}

impl ComputationDependencyRows {
    pub fn of(program: &TypedTrees) -> Self {
        let mut entries = declarations::collect_computation_declaration_units(program);
        if entries.len() > 1 && !entries.is_sorted_by_key(|(symbol, _)| constant_key(*symbol)) {
            entries.sort_by_key(|(symbol, _)| constant_key(*symbol));
        }
        let mut units = Vec::with_capacity(entries.len());
        let mut slots = Vec::with_capacity(entries.len());
        let mut i = 0;
        while i < entries.len() {
            let symbol = entries[i].0;
            let start = units.len() as u32;
            while i < entries.len() && entries[i].0 == symbol {
                units.push(entries[i].1);
                i += 1;
            }
            let len = units.len() as u32 - start;
            slots.push(LazyDependencySlot {
                symbol,
                units_start: start,
                units_len: len,
                computed: std::sync::OnceLock::new(),
            });
        }
        Self {
            sidecars: MachineSidecarIndex::default(),
            units,
            slots,
        }
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub fn slot_index(&self, symbol: SymbolHandle) -> Option<usize> {
        self.slots
            .binary_search_by_key(&constant_key(symbol), |slot| constant_key(slot.symbol))
            .ok()
    }

    pub fn row_at(&self, program: &TypedTrees, index: usize) -> (&[SymbolHandle], &[SymbolHandle]) {
        let slot = &self.slots[index];
        let row = slot.computed.get_or_init(|| {
            let start = slot.units_start as usize;
            let end = start + slot.units_len as usize;
            let mut collector = ComputationDependencies {
                owner: slot.symbol,
                ..Default::default()
            };
            for &unit in &self.units[start..end] {
                declarations::visit_declaration_unit(program, &mut collector, &self.sidecars, unit);
            }
            collector.finish();
            let dependencies = collector
                .rows
                .pop()
                .map(|(_, deps)| deps)
                .unwrap_or_default();
            let descriptions_only = collector
                .descriptions_only
                .pop()
                .map(|(_, desc)| desc)
                .unwrap_or_default();
            ComputedDependencyRow {
                dependencies,
                descriptions_only,
            }
        });
        (&row.dependencies, &row.descriptions_only)
    }

    /// Returns `(dependencies, descriptions_only)` for `owner` if indexed.
    pub fn dependencies_of(
        &self,
        program: &TypedTrees,
        owner: SymbolHandle,
    ) -> Option<(&[SymbolHandle], &[SymbolHandle])> {
        let index = self.slot_index(owner)?;
        Some(self.row_at(program, index))
    }

    /// Runtime and compile-time computations do not execute a declaration just by describing it.
    pub fn described_dependencies(
        &self,
        program: &TypedTrees,
        owner: SymbolHandle,
    ) -> &[SymbolHandle] {
        self.dependencies_of(program, owner)
            .map(|(_, descriptions_only)| descriptions_only)
            .unwrap_or(&[])
    }

    /// Computes the computation closure from `roots` using these precomputed
    /// dependency rows for unchanged base declarations and visiting only
    /// `extra_machines` (generated callers added onto `probe`).
    pub fn closure_with_extra_machines<'probe>(
        &self,
        probe: &'probe TypedTrees,
        extra_machines: impl IntoIterator<Item = &'probe crate::source_state::machine::Machine>,
        roots: impl IntoIterator<Item = SymbolHandle>,
        supplied_methods: &[(SymbolHandle, SymbolHandle)],
    ) -> Result<DeclarationSelection, &'static str> {
        let mut extra = ComputationDependencies::default();
        let sidecars = MachineSidecarIndex::default();
        for machine in extra_machines {
            if extra.declaration(machine.symbol) {
                visit_machine_with_sidecars(probe, &mut extra, machine, Some(&sidecars));
            }
        }
        extra.finish();
        if extra.rows.len() > 1
            && !extra
                .rows
                .is_sorted_by_key(|(symbol, _)| constant_key(*symbol))
        {
            extra
                .rows
                .sort_unstable_by_key(|(symbol, _)| constant_key(*symbol));
        }
        if extra.descriptions_only.len() > 1
            && !extra
                .descriptions_only
                .is_sorted_by_key(|(symbol, _)| constant_key(*symbol))
        {
            extra
                .descriptions_only
                .sort_unstable_by_key(|(symbol, _)| constant_key(*symbol));
        }

        let calls = collect_supplied_method_calls(probe, supplied_methods)?;

        let mut visited_extra = vec![false; extra.rows.len()];
        let mut visited_base = vec![false; self.len()];
        let mut pending = roots.into_iter().collect::<Vec<_>>();
        let mut declarations = Vec::new();
        while let Some(symbol) = pending.pop() {
            if !probe.symbols.symbols().nodes().is_valid(symbol) {
                return Err("computation demand contains a stale source declaration");
            }
            let symbol = probe.refusal_declaration(symbol);
            if !probe.symbols.symbols().nodes().is_valid(symbol) {
                return Err("computation demand lost its owning declaration");
            }
            if !extra.rows.is_empty()
                && let Ok(index) = extra
                    .rows
                    .binary_search_by_key(&constant_key(symbol), |(row_symbol, _)| {
                        constant_key(*row_symbol)
                    })
            {
                if std::mem::replace(&mut visited_extra[index], true) {
                    continue;
                }
                declarations.push(symbol);
                let only_described = if extra.descriptions_only.is_empty() {
                    &[]
                } else {
                    extra
                        .descriptions_only
                        .binary_search_by_key(&constant_key(symbol), |(row_symbol, _)| {
                            constant_key(*row_symbol)
                        })
                        .map(|i| extra.descriptions_only[i].1.as_slice())
                        .unwrap_or(&[])
                };
                enqueue_dependency_edges(
                    &extra.rows[index].1,
                    only_described,
                    &mut declarations,
                    &mut pending,
                );
            } else if let Some(index) = self.slot_index(symbol) {
                if std::mem::replace(&mut visited_base[index], true) {
                    continue;
                }
                declarations.push(symbol);
                let (edges, only_described) = self.row_at(probe, index);
                enqueue_dependency_edges(edges, only_described, &mut declarations, &mut pending);
            } else {
                declarations.push(symbol);
            }
            if !calls.is_empty() {
                let start = calls.partition_point(|(requirement, _)| {
                    constant_key(*requirement) < constant_key(symbol)
                });
                pending.extend(
                    calls[start..]
                        .iter()
                        .take_while(|(requirement, _)| *requirement == symbol)
                        .map(|(_, instance)| *instance),
                );
            }
        }
        Ok(DeclarationSelection::from_symbols(declarations))
    }
}

/// One place where a visited declaration names a constant. `expression` is
/// invalid when the name sits in a type position rather than an expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConstantUse {
    pub constant: SymbolHandle,
    pub expression: ExpressionHandle,
}

/// Collects the places where chosen declarations name chosen constants.
///
/// Two readers ask this. Build-time evaluation asks which declaration reads
/// a constant no stage evaluated; a Build admission asks whether the
/// declarations of its accepted module read any constant at all. Both walk
/// declarations with the ordinary reference visitor, so a constant reached
/// through a type position or a static argument counts like one named in a
/// body.
pub struct ConstantUses<Include> {
    /// The constants looked for, sorted by `constant_key`.
    constants: Vec<SymbolHandle>,
    /// Whether a declaration's own references are uses.
    include: Include,
    expression: ExpressionHandle,
    uses: Vec<ConstantUse>,
}

pub(super) fn constant_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

impl<Include: FnMut(SymbolHandle) -> bool> ConstantUses<Include> {
    pub fn new(mut constants: Vec<SymbolHandle>, include: Include) -> Self {
        if constants.len() > 1 && !constants.is_sorted_by_key(|symbol| constant_key(*symbol)) {
            constants.sort_unstable_by_key(|symbol| constant_key(*symbol));
        }
        Self {
            constants,
            include,
            expression: ExpressionHandle::invalid(),
            uses: Vec::new(),
        }
    }

    /// The uses in source visiting order, one per naming occurrence.
    pub fn into_uses(self) -> Vec<ConstantUse> {
        self.uses
    }
}

impl<Include> Extend<SymbolHandle> for ConstantUses<Include> {
    fn extend<Symbols: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: Symbols) {
        if self.constants.is_empty() {
            return;
        }
        for symbol in symbols {
            if self
                .constants
                .binary_search_by_key(&constant_key(symbol), |constant| constant_key(*constant))
                .is_ok()
            {
                self.uses.push(ConstantUse {
                    constant: symbol,
                    expression: self.expression,
                });
            }
        }
    }
}

impl<Include: FnMut(SymbolHandle) -> bool> TypedReferences for ConstantUses<Include> {
    fn declaration(&mut self, symbol: SymbolHandle) -> bool {
        self.expression = ExpressionHandle::invalid();
        (self.include)(symbol)
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        self.expression = expression;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declaration_selection_include_handles_tail_duplicate_and_out_of_order_inserts() {
        let s = |index, generation| SymbolHandle::from_parts(index, generation);
        let mut selection = DeclarationSelection::from_symbols([]);
        selection.include(s(2, 1));
        selection.include(s(5, 1));
        selection.include(s(5, 1));
        selection.include(s(5, 2));
        selection.include(s(1, 1));
        selection.include(s(3, 1));
        assert_eq!(
            selection.explicit_symbols(),
            Some(&[s(1, 1), s(2, 1), s(3, 1), s(5, 1), s(5, 2)][..])
        );
        assert!(selection.contains(s(3, 1)));
        assert!(!selection.contains(s(4, 1)));

        let mut excluded = DeclarationSelection::all().excluding(&selection);
        assert!(!excluded.contains(s(3, 1)));
        assert!(excluded.contains(s(4, 1)));
        excluded.include(s(3, 1));
        assert!(excluded.contains(s(3, 1)));
    }

    #[test]
    fn supplied_method_index_matches_linear_lookup_past_inline_limit() {
        let s = |index, generation| SymbolHandle::from_parts(index, generation);
        let small = vec![(s(10, 1), s(20, 1)), (s(11, 1), s(20, 1))];
        let small_index = SuppliedMethodIndex::new(&small);
        assert!(small_index.has_member(s(20, 1)));
        assert!(!small_index.has_member(s(21, 1)));
        assert!(small_index.contains_pair(s(10, 1), s(20, 1)));
        assert!(!small_index.contains_pair(s(12, 1), s(20, 1)));

        let mut large = Vec::new();
        for pair_index in (0u32..32u32).rev() {
            let requirement = s(100 + pair_index, 1);
            let member = s(200 + (pair_index % 12), 1);
            large.push((requirement, member));
            large.push((requirement, member));
        }
        let large_index = SuppliedMethodIndex::new(&large);
        for member_offset in 0u32..16u32 {
            let member = s(200 + member_offset, 1);
            assert_eq!(large_index.has_member(member), member_offset < 12);
        }
        for pair_index in 0u32..32u32 {
            let requirement = s(100 + pair_index, 1);
            let matching_member = s(200 + (pair_index % 12), 1);
            let other_member = s(200 + ((pair_index + 1) % 12), 1);
            assert!(large_index.contains_pair(requirement, matching_member));
            assert!(!large_index.contains_pair(requirement, other_member));
        }
        assert!(!large_index.contains_pair(s(999, 1), s(200, 1)));
    }
}
