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
        let key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
        let mut calls = Vec::new();
        if !supplied_methods.is_empty() {
            for receipt in program.machine_specializations.iter() {
                if !supplied_methods
                    .iter()
                    .any(|(_, member)| *member == receipt.template)
                {
                    continue;
                }
                program.specialization_binding_declaration(receipt)?;
                let application = program
                    .expression_table
                    .static_machine_application(receipt.binding_application);
                if let Some(requirement) =
                    program.closed_requirement_application(application.registration_operation)
                    && supplied_methods.contains(&(requirement.template, receipt.template))
                {
                    calls.push((requirement.signature.symbol, receipt.instance));
                }
            }
            calls.sort_unstable_by_key(|(requirement, _)| key(*requirement));
        }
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
                for &edge in edges {
                    if !edge.is_valid() {
                        continue;
                    }
                    if only_described
                        .binary_search_by_key(&key(edge), |symbol| key(*symbol))
                        .is_ok()
                    {
                        // A declaration only referenced for metadata reflection
                        // contributes its own identity, not its body or signature.
                        declarations.push(edge);
                    } else {
                        pending.push(edge);
                    }
                }
            } else {
                declarations.push(symbol);
            }
            if !calls.is_empty() {
                let start =
                    calls.partition_point(|(requirement, _)| key(*requirement) < key(symbol));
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
        symbols.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        symbols.dedup();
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
        let position = self
            .symbols
            .binary_search_by_key(&(symbol.arena_index(), symbol.generation()), |symbol| {
                (symbol.arena_index(), symbol.generation())
            });
        match (self.excluded, position) {
            (false, Err(position)) => self.symbols.insert(position, symbol),
            (true, Ok(position)) => {
                self.symbols.remove(position);
            }
            _ => {}
        }
    }
}

fn sorted_symbol_union(left: &[SymbolHandle], right: &[SymbolHandle]) -> Vec<SymbolHandle> {
    use std::cmp::Ordering;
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
    described_types: Vec<TypeReferenceHandle>,
}

impl ComputationDependencies {
    pub(super) fn finish(&mut self) {
        if !self.owner.is_valid() {
            self.current.clear_reuse();
            return;
        }
        self.described_types.clear();
        let mut described: Vec<_> = self
            .current
            .descriptor_symbols
            .difference(&self.current.symbols)
            .copied()
            .collect();
        if !described.is_empty() {
            described.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
            self.descriptions_only.push((self.owner, described));
        }
        let mut dependencies =
            Vec::with_capacity(self.current.symbols.len() + self.current.descriptor_symbols.len());
        dependencies.extend(self.current.symbols.iter().copied());
        dependencies.extend(self.current.descriptor_symbols.iter().copied());
        dependencies.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
        dependencies.dedup();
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
            if let Err(index) = self
                .described_types
                .binary_search_by_key(&(reference.arena_index(), reference.generation()), |item| {
                    (item.arena_index(), item.generation())
                })
            {
                self.described_types.insert(index, reference);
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
        entries.sort_by_key(|(symbol, _)| (symbol.arena_index(), symbol.generation()));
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
            .binary_search_by_key(&(symbol.arena_index(), symbol.generation()), |slot| {
                (slot.symbol.arena_index(), slot.symbol.generation())
            })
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
        let key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
        let mut extra = ComputationDependencies::default();
        let sidecars = MachineSidecarIndex::default();
        for machine in extra_machines {
            if extra.declaration(machine.symbol) {
                visit_machine_with_sidecars(probe, &mut extra, machine, Some(&sidecars));
            }
        }
        extra.finish();
        extra.rows.sort_unstable_by_key(|(symbol, _)| key(*symbol));
        extra
            .descriptions_only
            .sort_unstable_by_key(|(symbol, _)| key(*symbol));

        let mut calls = Vec::new();
        if !supplied_methods.is_empty() {
            for receipt in probe.machine_specializations.iter() {
                if !supplied_methods
                    .iter()
                    .any(|(_, member)| *member == receipt.template)
                {
                    continue;
                }
                probe.specialization_binding_declaration(receipt)?;
                let application = probe
                    .expression_table
                    .static_machine_application(receipt.binding_application);
                if let Some(requirement) =
                    probe.closed_requirement_application(application.registration_operation)
                    && supplied_methods.contains(&(requirement.template, receipt.template))
                {
                    calls.push((requirement.signature.symbol, receipt.instance));
                }
            }
            calls.sort_unstable_by_key(|(requirement, _)| key(*requirement));
        }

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
            if let Ok(index) = extra
                .rows
                .binary_search_by_key(&key(symbol), |(row_symbol, _)| key(*row_symbol))
            {
                if std::mem::replace(&mut visited_extra[index], true) {
                    continue;
                }
                declarations.push(symbol);
                let only_described = extra
                    .descriptions_only
                    .binary_search_by_key(&key(symbol), |(row_symbol, _)| key(*row_symbol))
                    .map(|i| extra.descriptions_only[i].1.as_slice())
                    .unwrap_or(&[]);
                for &edge in &extra.rows[index].1 {
                    if !edge.is_valid() {
                        continue;
                    }
                    if only_described
                        .binary_search_by_key(&key(edge), |item| key(*item))
                        .is_ok()
                    {
                        declarations.push(edge);
                    } else {
                        pending.push(edge);
                    }
                }
            } else if let Some(index) = self.slot_index(symbol) {
                if std::mem::replace(&mut visited_base[index], true) {
                    continue;
                }
                declarations.push(symbol);
                let (edges, only_described) = self.row_at(probe, index);
                for &edge in edges {
                    if !edge.is_valid() {
                        continue;
                    }
                    if only_described
                        .binary_search_by_key(&key(edge), |item| key(*item))
                        .is_ok()
                    {
                        declarations.push(edge);
                    } else {
                        pending.push(edge);
                    }
                }
            } else {
                declarations.push(symbol);
            }
            if !calls.is_empty() {
                let start =
                    calls.partition_point(|(requirement, _)| key(*requirement) < key(symbol));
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
        constants.sort_unstable_by_key(|symbol| constant_key(*symbol));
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
