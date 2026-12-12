use crate::declaration_selection::CollectionMeasure;
use crate::expressions::expression::domain_membership::{
    lower_case_membership_expression, lower_domain_membership_expression,
};
use crate::expressions::expression::name_paths::{
    lower_name_path_members_into_table, lower_table_name_path_node_into_table,
};
use crate::expressions::expression::native_code_layout::lower_request;
use crate::expressions::expression::operators::lower_binary_operator;
use crate::expressions::expression::{
    lower_static_machine_argument, lower_static_machine_argument_with_occurrences,
};
use crate::expressions::proposition::is_proposition_call_target;
use crate::lowerer::name::lower_name;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::types::type_reference::{
    lower_type_reference_into_trees_with_exposure, lower_type_reference_into_trees_with_origins,
};
use diagnostics::Diagnostic;
use resolved::expression::display_name_path;
use resolved::types::TypeReference;

pub(crate) mod match_dispatch;

#[derive(Clone)]
struct NullaryErasedInitializer {
    field_name: resolved::name::DiagnosticName,
    field_symbol: symbols::SymbolHandle,
    type_name: resolved::name::DiagnosticName,
    type_symbol: symbols::SymbolHandle,
    variant_name: resolved::name::DiagnosticName,
    variant_symbol: symbols::SymbolHandle,
}

pub(crate) struct ExpressionTableLowerer<'program, 'target> {
    pub(crate) program: Option<&'program resolved::SymbolResolvedTrees>,
    generic_origins:
        Option<&'target crate::types::type_reference::generic_origins::GenericOriginIndex>,
    pub(crate) source: &'program resolved::expression::ExpressionTable,
    pub(crate) target_trees: &'target mut typed::TypedTrees,
    local_types: Option<&'target crate::expressions::statement::LocalTypes>,
    symbol_substitution: Option<(symbols::SymbolHandle, typed::expression::ExpressionHandle)>,
    source_owner: symbols::SymbolHandle,
    /// Tracks proposition-only placement diagnostics. Calls and value
    /// children leave this context explicitly; comparison meaning is unchanged.
    pub(crate) fact_position: bool,
    /// True anywhere inside a contract/proof fact (including
    /// arguments to mathematical definitions like `IsMere(R(a, b))`).
    proof_context: bool,
    /// Whether a suffixed policy operator may appear here.
    /// Preparation types one against its operands' carrier, and it
    /// reads executable statements and the contracts of machines
    /// and their states. Every other position rejects the suffix
    /// here instead of letting it be checked as the bare Exact
    /// operator.
    admits_policy_operators: bool,
    lowered_expressions: LoweredExpressionIndex,
    match_captures: Vec<(
        arena::Handle<resolved::expression::MatchSubjectCapture>,
        arena::Handle<typed::expression::CompletedValueCapture>,
    )>,
    /// Set when a body statement owns this lowering: a block
    /// value's statements are typed by that statement's lowering.
    /// Elsewhere a block is refused.
    pending_blocks: Option<&'target mut Vec<crate::lowerer::PendingBlock>>,
}

const INLINE_LOWERED_EXPRESSION_LIMIT: usize = 16;
const EMPTY_EXPRESSION_BUCKET: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct LoweredExpressionEntry {
    source: resolved::expression::ExpressionHandle,
    fact_position: bool,
    lowered: typed::expression::ExpressionHandle,
}

enum LoweredExpressionIndex {
    Inline {
        entries: [LoweredExpressionEntry; INLINE_LOWERED_EXPRESSION_LIMIT],
        len: usize,
    },
    Indexed {
        entries: Vec<LoweredExpressionEntry>,
        source_buckets: Vec<u32>,
        lowered_buckets: Vec<u32>,
    },
}

impl LoweredExpressionIndex {
    fn new() -> Self {
        Self::Inline {
            entries: [LoweredExpressionEntry {
                source: resolved::expression::ExpressionHandle::invalid(),
                fact_position: false,
                lowered: typed::expression::ExpressionHandle::invalid(),
            }; INLINE_LOWERED_EXPRESSION_LIMIT],
            len: 0,
        }
    }

    fn hash_source_key(
        source: resolved::expression::ExpressionHandle,
        fact_position: bool,
    ) -> usize {
        let packed = (source.arena_index() as u64) | ((source.generation() as u64) << 32);
        let mixed = packed.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (u64::from(fact_position).wrapping_mul(0xc2b2_ae3d_27d4_eb4f));
        (mixed ^ (mixed >> 32)) as usize
    }

    fn hash_lowered_key(lowered: typed::expression::ExpressionHandle) -> usize {
        let packed = (lowered.arena_index() as u64) | ((lowered.generation() as u64) << 32);
        let mixed = packed.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn insert_source_bucket_if_absent(
        entries: &[LoweredExpressionEntry],
        source_buckets: &mut [u32],
        source: resolved::expression::ExpressionHandle,
        fact_position: bool,
        entry_slot: u32,
    ) {
        let bucket_mask = source_buckets.len() - 1;
        let mut bucket_index = Self::hash_source_key(source, fact_position) & bucket_mask;
        loop {
            let existing_slot = source_buckets[bucket_index];
            if existing_slot == EMPTY_EXPRESSION_BUCKET {
                source_buckets[bucket_index] = entry_slot;
                return;
            }
            let existing = entries[existing_slot as usize];
            if existing.source == source && existing.fact_position == fact_position {
                return;
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
    }

    fn insert_lowered_bucket_overwrite(
        entries: &[LoweredExpressionEntry],
        lowered_buckets: &mut [u32],
        lowered: typed::expression::ExpressionHandle,
        entry_slot: u32,
    ) {
        let bucket_mask = lowered_buckets.len() - 1;
        let mut bucket_index = Self::hash_lowered_key(lowered) & bucket_mask;
        loop {
            let existing_slot = lowered_buckets[bucket_index];
            if existing_slot == EMPTY_EXPRESSION_BUCKET {
                lowered_buckets[bucket_index] = entry_slot;
                return;
            }
            if entries[existing_slot as usize].lowered == lowered {
                lowered_buckets[bucket_index] = entry_slot;
                return;
            }
            bucket_index = (bucket_index + 1) & bucket_mask;
        }
    }

    fn get(
        &self,
        source: resolved::expression::ExpressionHandle,
        fact_position: bool,
    ) -> Option<typed::expression::ExpressionHandle> {
        match self {
            Self::Inline { entries, len } => entries[..*len]
                .iter()
                .find(|entry| entry.source == source && entry.fact_position == fact_position)
                .map(|entry| entry.lowered),
            Self::Indexed {
                entries,
                source_buckets,
                ..
            } => {
                let bucket_mask = source_buckets.len() - 1;
                let mut bucket_index = Self::hash_source_key(source, fact_position) & bucket_mask;
                for _ in 0..source_buckets.len() {
                    let entry_slot = source_buckets[bucket_index];
                    if entry_slot == EMPTY_EXPRESSION_BUCKET {
                        return None;
                    }
                    let entry = entries[entry_slot as usize];
                    if entry.source == source && entry.fact_position == fact_position {
                        return Some(entry.lowered);
                    }
                    bucket_index = (bucket_index + 1) & bucket_mask;
                }
                None
            }
        }
    }

    fn contains(
        &self,
        source: resolved::expression::ExpressionHandle,
        fact_position: bool,
    ) -> bool {
        self.get(source, fact_position).is_some()
    }

    fn last_source_for_lowered(
        &self,
        lowered: typed::expression::ExpressionHandle,
    ) -> Option<resolved::expression::ExpressionHandle> {
        match self {
            Self::Inline { entries, len } => entries[..*len]
                .iter()
                .rev()
                .find(|entry| entry.lowered == lowered)
                .map(|entry| entry.source),
            Self::Indexed {
                entries,
                lowered_buckets,
                ..
            } => {
                let bucket_mask = lowered_buckets.len() - 1;
                let mut bucket_index = Self::hash_lowered_key(lowered) & bucket_mask;
                for _ in 0..lowered_buckets.len() {
                    let entry_slot = lowered_buckets[bucket_index];
                    if entry_slot == EMPTY_EXPRESSION_BUCKET {
                        return None;
                    }
                    let entry = entries[entry_slot as usize];
                    if entry.lowered == lowered {
                        return Some(entry.source);
                    }
                    bucket_index = (bucket_index + 1) & bucket_mask;
                }
                None
            }
        }
    }

    fn insert(
        &mut self,
        source: resolved::expression::ExpressionHandle,
        fact_position: bool,
        lowered: typed::expression::ExpressionHandle,
    ) {
        let new_entry = LoweredExpressionEntry {
            source,
            fact_position,
            lowered,
        };
        match self {
            Self::Inline { entries, len } => {
                if *len < INLINE_LOWERED_EXPRESSION_LIMIT {
                    entries[*len] = new_entry;
                    *len += 1;
                    return;
                }
                let initial_bucket_capacity =
                    (INLINE_LOWERED_EXPRESSION_LIMIT * 4).next_power_of_two();
                let mut indexed_entries = Vec::with_capacity(INLINE_LOWERED_EXPRESSION_LIMIT * 2);
                indexed_entries.extend_from_slice(entries);
                indexed_entries.push(new_entry);
                let mut source_buckets = vec![EMPTY_EXPRESSION_BUCKET; initial_bucket_capacity];
                let mut lowered_buckets = vec![EMPTY_EXPRESSION_BUCKET; initial_bucket_capacity];
                for (entry_index, entry) in indexed_entries.iter().enumerate() {
                    let entry_slot =
                        u32::try_from(entry_index).expect("LoweredExpressionIndex entry overflow");
                    Self::insert_source_bucket_if_absent(
                        &indexed_entries,
                        &mut source_buckets,
                        entry.source,
                        entry.fact_position,
                        entry_slot,
                    );
                    Self::insert_lowered_bucket_overwrite(
                        &indexed_entries,
                        &mut lowered_buckets,
                        entry.lowered,
                        entry_slot,
                    );
                }
                *self = Self::Indexed {
                    entries: indexed_entries,
                    source_buckets,
                    lowered_buckets,
                };
            }
            Self::Indexed {
                entries,
                source_buckets,
                lowered_buckets,
            } => {
                let next_entry_count = entries.len() + 1;
                if next_entry_count * 10 > source_buckets.len() * 7 {
                    let next_bucket_capacity = source_buckets.len() * 2;
                    let mut next_source_buckets =
                        vec![EMPTY_EXPRESSION_BUCKET; next_bucket_capacity];
                    let mut next_lowered_buckets =
                        vec![EMPTY_EXPRESSION_BUCKET; next_bucket_capacity];
                    for (entry_index, entry) in entries.iter().enumerate() {
                        let entry_slot = u32::try_from(entry_index)
                            .expect("LoweredExpressionIndex entry overflow");
                        Self::insert_source_bucket_if_absent(
                            entries,
                            &mut next_source_buckets,
                            entry.source,
                            entry.fact_position,
                            entry_slot,
                        );
                        Self::insert_lowered_bucket_overwrite(
                            entries,
                            &mut next_lowered_buckets,
                            entry.lowered,
                            entry_slot,
                        );
                    }
                    *source_buckets = next_source_buckets;
                    *lowered_buckets = next_lowered_buckets;
                }
                let entry_slot =
                    u32::try_from(entries.len()).expect("LoweredExpressionIndex entry overflow");
                entries.push(new_entry);
                Self::insert_source_bucket_if_absent(
                    entries,
                    source_buckets,
                    source,
                    fact_position,
                    entry_slot,
                );
                Self::insert_lowered_bucket_overwrite(
                    entries,
                    lowered_buckets,
                    lowered,
                    entry_slot,
                );
            }
        }
    }
}

impl<'program, 'target> ExpressionTableLowerer<'program, 'target> {
    pub(super) fn types_at(
        &mut self,
        program: &'program resolved::SymbolResolvedTrees,
        subject: resolved::expression::ExpressionHandle,
    ) -> crate::expressions::result_types::ExpressionTypes<'program, '_> {
        crate::expressions::result_types::ExpressionTypes {
            source_trees: program,
            expressions: self.source,
            typed_trees: self.target_trees,
            source_owner: self.source_owner,
            type_reference_exposure: self.source.authored_expression_exposure(subject),
            locals: self.local_types,
        }
    }

    pub(crate) fn new(
        program: Option<&'program resolved::SymbolResolvedTrees>,
        source: &'program resolved::expression::ExpressionTable,
        target_trees: &'target mut typed::TypedTrees,
        symbol_substitution: Option<(symbols::SymbolHandle, typed::expression::ExpressionHandle)>,
    ) -> Self {
        Self {
            program,
            generic_origins: None,
            source,
            target_trees,
            symbol_substitution,
            local_types: None,
            source_owner: symbols::SymbolHandle::invalid(),
            fact_position: false,
            proof_context: false,
            admits_policy_operators: false,
            lowered_expressions: LoweredExpressionIndex::new(),
            match_captures: Vec::new(),
            pending_blocks: None,
        }
    }

    pub(crate) fn for_body(lowerer: &'target mut crate::lowerer::Lowerer<'program>) -> Self {
        let program = lowerer.source_trees;
        let mut expressions = Self::new(
            Some(program),
            &program.tables.bodies.expressions,
            &mut lowerer.typed_trees,
            None,
        )
        .with_source_owner(lowerer.source_owner)
        .admitting_policy_operators(true)
        .collecting_blocks(&mut lowerer.pending_blocks, &lowerer.block_captures);
        expressions.generic_origins = Some(&lowerer.generic_origins);
        expressions.local_types = Some(&lowerer.local_types);
        expressions
    }

    pub(crate) fn with_source_owner(mut self, owner: symbols::SymbolHandle) -> Self {
        self.source_owner = owner;
        self
    }

    /// Lower a body statement's expression: blocks go to
    /// `pending`, and the statements of an enclosing block see
    /// its match captures.
    pub(crate) fn collecting_blocks(
        mut self,
        pending: &'target mut Vec<crate::lowerer::PendingBlock>,
        captures: &[crate::lowerer::BlockCapture],
    ) -> Self {
        self.pending_blocks = Some(pending);
        self.match_captures = captures.to_vec();
        self
    }

    /// A block value: its final value now, its statements once the
    /// statement holding it is typed, in that body's scope.
    fn lower_block(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
        block: resolved::expression::TableBlockExpression,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        let span = self.source.source_span(expression);
        if self.fact_position || self.pending_blocks.is_none() {
            return Err(Diagnostic::error(
                "a block value is a dispatch arm of an executable body; it cannot appear in this position",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::BlockValuePositionInvalid)
            .with_source_span(span));
        }
        if block.statement_nodes.len() != block.statements.len() {
            return Err(
                Diagnostic::error("a block value lost its published statements")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::BlockValuePositionInvalid)
                    .with_source_span(span),
            );
        }
        let tail = self.lower_value(block.tail)?;
        let lowered = self
            .target()
            .insert(typed::expression::ExpressionNode::Block(
                typed::expression::TableBlockExpression {
                    statements: arena::HandleSpan::empty(),
                    tail,
                },
            ));
        let captures = self.match_captures.clone();
        if let Some(pending) = self.pending_blocks.as_mut() {
            pending.push(crate::lowerer::PendingBlock {
                block: lowered,
                statements: block.statement_nodes,
                captures,
            });
        }
        Ok(lowered)
    }

    pub(crate) fn target(&mut self) -> &mut typed::expression::ExpressionTable {
        &mut self.target_trees.expression_table
    }

    fn retain_builtin_type_reference(
        &mut self,
        atom: symbols::BuiltinTypeAtom,
    ) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
        let Some(program) = self.program else {
            return Ok(typed::types::TypeReferenceHandle::invalid());
        };
        let symbol = program.symbols.builtin_atom_symbol(atom).ok_or_else(|| {
            Diagnostic::error("typed expression lost its compiler-installed builtin type")
                .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
        })?;
        Ok(self
            .target_trees
            .type_reference_table
            .find_named_type_reference(symbol)
            .unwrap_or_else(|| {
                self.target_trees.type_reference_table.insert(
                    typed::types::TypeReferenceNode::Named {
                        symbol,
                        name: typed::name::Identifier::generated(atom.symbol_name().as_ref()),
                    },
                )
            }))
    }

    pub(crate) fn in_fact_position(mut self) -> Self {
        self.fact_position = true;
        self.proof_context = true;
        self
    }

    pub(crate) fn admitting_policy_operators(mut self, admitted: bool) -> Self {
        self.admits_policy_operators = admitted;
        self
    }

    fn retain_data_type_reference(&mut self, symbol: symbols::SymbolHandle) {
        let Some(program) = self.program else {
            return;
        };
        let Some(owner) = program.data_definition_by_symbol(symbol) else {
            return;
        };
        if !owner.type_parameters.is_empty()
            || self
                .target_trees
                .type_reference_table
                .find_named_type_reference(symbol)
                .is_some()
        {
            return;
        }
        self.target_trees
            .type_reference_table
            .insert(typed::types::TypeReferenceNode::Named {
                symbol,
                name: lower_name(&owner.name),
            });
    }

    pub(super) fn finalize_generated_call_selection(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
        selected_target: symbols::SymbolHandle,
    ) -> Result<(), Diagnostic> {
        let occurrences = self
            .source
            .authored_selection_occurrences(expression)
            .filter(|occurrence| {
                self.target_trees
                    .authored_declaration_selections()
                    .get(*occurrence)
                    .is_some_and(|selection| {
                        selection.kind()
                            == crate::declaration_selection::AuthoredDeclarationSelectionKind::Call
                    })
            })
            .collect::<Vec<_>>();
        let [occurrence] = occurrences.as_slice() else {
            return Err(Diagnostic::error(format!(
                "rewritten call retains {} call selections; expected one",
                occurrences.len()
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid));
        };

        crate::expressions::call_and_product_selections::bind_generated_call_selection(
            self.target_trees,
            *occurrence,
            selected_target,
        )?;
        Ok(())
    }

    fn lower_requirement_binding_expression(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
        binding: &resolved::expression::TableRequirementBinding,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        let span = self.source.source_span(expression);
        let refuse = |message: String| {
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::TypingRefusalKind::RuntimeCallableInvalid)
                .with_source_span(span)
        };
        let resolved::expression::ExpressionNode::Name(path) =
            self.source.expression(binding.machine)
        else {
            return Err(refuse(
                "the operand of a requirement binding expression must be a plain machine declaration; fields, calls, and handed values cannot be bound".to_owned(),
            ));
        };
        if !path.symbol.is_valid()
            || !self
                .target_trees
                .symbols
                .symbols()
                .nodes()
                .is_valid(path.symbol)
        {
            return Err(refuse(
                "the operand of a requirement binding expression has no resolved machine declaration".to_owned(),
            ));
        }
        let kind = self.target_trees.symbols.get(path.symbol).kind;
        match kind {
            symbols::SymbolKind::Parameter
            | symbols::SymbolKind::Local
            | symbols::SymbolKind::Const
            | symbols::SymbolKind::MachineParameter
            | symbols::SymbolKind::ConformanceParameter
            | symbols::SymbolKind::TypeParameter
            | symbols::SymbolKind::Field => {
                return Err(refuse(format!(
                    "cannot bind `{}` to a requirement; only a plain machine can be bound (wrap it in an adapter machine)",
                    self.target_trees.symbols.name(path.symbol),
                )));
            }
            symbols::SymbolKind::Machine | symbols::SymbolKind::State => {}
            _ => {
                return Err(refuse(format!(
                    "`{}` is not a plain machine declaration and cannot be bound to a requirement",
                    self.target_trees.symbols.name(path.symbol),
                )));
            }
        }
        let program = self.program.ok_or_else(|| {
            Diagnostic::error("requirement binding expression requires its resolved program")
                .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                .with_source_span(span)
        })?;
        let owner_symbol = if kind == symbols::SymbolKind::State {
            self.target_trees.symbols.get(path.symbol).parent
        } else {
            path.symbol
        };
        let resolved_machine = program.machine(owner_symbol).ok_or_else(|| {
            refuse(format!(
                "`{}` is not a plain machine declaration and cannot be bound to a requirement",
                self.target_trees.symbols.name(path.symbol),
            ))
        })?;
        let is_inline_conformer = program.conformances.iter().any(|conformance| {
            conformance
                .rows
                .iter()
                .any(|row| row.source.owns_realization() && row.realization_machine == owner_symbol)
        }) || (program.symbols.get(owner_symbol).parent.is_valid()
            && program
                .symbols
                .get(program.symbols.get(owner_symbol).parent)
                .kind
                == symbols::SymbolKind::Conformance);
        if !resolved_machine.satisfies.is_empty() || is_inline_conformer {
            return Err(refuse(format!(
                "cannot bind declared conformer `{}` with a binding expression; it is already bound to its requirement and cannot be rebound",
                self.target_trees.symbols.name(owner_symbol),
            )));
        }
        if resolved_machine.supply_mode.is_boundary_declaration() {
            return Err(refuse(format!(
                "cannot bind boundary declaration `{}` with a binding expression",
                self.target_trees.symbols.name(owner_symbol),
            )));
        }
        let entry_handle = program
            .machine_state_handles(resolved_machine.states)
            .first()
            .copied()
            .ok_or_else(|| {
                refuse(format!(
                    "machine `{}` has no entry state to bind",
                    self.target_trees.symbols.name(owner_symbol),
                ))
            })?;
        let entry = program.tables.declarations.machine_states.get(entry_handle);
        if kind == symbols::SymbolKind::State && path.symbol != entry.symbol {
            return Err(refuse(format!(
                "cannot bind non-entry state `{}` to a requirement",
                self.target_trees.symbols.name(path.symbol),
            )));
        }
        if !binding.trait_symbol.is_valid()
            || !binding.declaring_trait_symbol.is_valid()
            || !binding.requirement_symbol.is_valid()
        {
            return Err(refuse(format!(
                "binding expression `{}::{}` does not resolve to one exact trait requirement",
                binding.trait_name, binding.requirement,
            )));
        }
        let exposure = self.source.authored_expression_exposure(expression);
        let trait_arguments = program
            .child_type_references(binding.trait_arguments)
            .iter()
            .map(|reference| {
                lower_type_reference_into_trees_with_origins(
                    program,
                    self.generic_origins,
                    self.target_trees,
                    reference,
                    exposure,
                )
            })
            .collect::<Result<Vec<_>, Diagnostic>>()?;
        let contract = self
            .target_trees
            .tables
            .runtime_callable_lowering
            .applied_requirement(
                &mut self.target_trees.tables.runtime_callable_contracts,
                binding.trait_symbol,
                binding.requirement_symbol,
                binding.declaring_trait_symbol,
                trait_arguments.clone(),
            );
        let type_reference = self
            .target_trees
            .type_reference_table
            .insert(typed::types::TypeReferenceNode::Callable { contract });
        let explicit_binding = Box::new(typed::callable_values::ExplicitRequirementBinding {
            trait_symbol: binding.trait_symbol,
            declaring_trait_symbol: binding.declaring_trait_symbol,
            trait_arguments,
            requirement_symbol: binding.requirement_symbol,
        });
        let mut selected = if path.static_application.is_valid() {
            let static_arg = self
                .source
                .static_member(path.static_application)
                .ok_or_else(|| {
                    Diagnostic::error("bound machine lost its static application")
                        .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                        .with_source_span(span)
                })?;
            lower_static_machine_argument(self.program, self.target_trees, exposure, static_arg)?
        } else {
            let names = self
                .source
                .name_path_members(path.members)
                .iter()
                .map(lower_name)
                .collect::<Vec<_>>()
                .into_boxed_slice();
            typed::expression::StaticMachineArgument {
                path: names,
                symbol: entry.symbol,
                ..Default::default()
            }
        };
        selected.requirement_binding = Some(explicit_binding.clone());
        let machine_name = lower_name(&resolved_machine.name);
        let application = self
            .target_trees
            .expression_table
            .retain_static_machine_application(owner_symbol, machine_name, &[]);
        let row = self
            .target_trees
            .expression_table
            .static_machine_application_mut(application);
        row.lexical_owner = if self.source_owner.is_valid() {
            self.source_owner
        } else {
            owner_symbol
        };
        row.binding_declaration = owner_symbol;
        let lowered = self
            .target()
            .insert(typed::expression::ExpressionNode::MachineValue(Box::new(
                typed::callable_values::MachineValue {
                    type_reference,
                    selected,
                    application,
                    conformance: symbols::SymbolHandle::invalid(),
                    requirement: binding.requirement_symbol,
                    requirement_binding: Some(explicit_binding),
                },
            )));
        self.target()
            .set_construction_required_type_reference(lowered, type_reference);
        Ok(lowered)
    }

    pub(crate) fn lower(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        if !expression.is_valid() {
            return Ok(typed::expression::ExpressionHandle::invalid());
        }
        if matches!(
            self.source.expression(expression),
            resolved::expression::ExpressionNode::Binary(_)
                | resolved::expression::ExpressionNode::Unary(_)
        ) {
            self.prelower_expression_chain(expression)?;
        }
        self.lower_single(expression)
    }

    fn prelower_expression_chain(
        &mut self,
        root: resolved::expression::ExpressionHandle,
    ) -> Result<(), Diagnostic> {
        let saved_fact_position = self.fact_position;
        let mut work = vec![(root, saved_fact_position, false)];
        let result = (|| {
            while let Some((expr, fp, expanded)) = work.pop() {
                if !expr.is_valid() || self.lowered_expressions.contains(expr, fp) {
                    continue;
                }
                if !expanded {
                    match self.source.expression(expr) {
                        resolved::expression::ExpressionNode::Binary(binary) => {
                            let child_fp = if matches!(
                                binary.operator,
                                resolved::expression::BinaryOperator::And
                                    | resolved::expression::BinaryOperator::Or
                                    | resolved::expression::BinaryOperator::Equal
                                    | resolved::expression::BinaryOperator::NotEqual
                            ) {
                                fp
                            } else {
                                false
                            };
                            work.push((expr, fp, true));
                            work.push((binary.right, child_fp, false));
                            work.push((binary.left, child_fp, false));
                            continue;
                        }
                        resolved::expression::ExpressionNode::Unary(unary) => {
                            let child_fp = if unary.operator
                                == resolved::expression::UnaryOperator::LogicalNot
                            {
                                fp
                            } else {
                                false
                            };
                            work.push((expr, fp, true));
                            work.push((unary.operand, child_fp, false));
                            continue;
                        }
                        _ => {}
                    }
                }
                self.fact_position = fp;
                self.lower_single(expr)?;
            }
            Ok(())
        })();
        self.fact_position = saved_fact_position;
        result
    }

    fn lower_single(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        if !expression.is_valid() {
            return Ok(typed::expression::ExpressionHandle::invalid());
        }
        if let Some(lowered) = self.lowered_expressions.get(expression, self.fact_position) {
            return Ok(lowered);
        }
        let source_span = self.source.source_span(expression);
        let has_selection_occurrences =
            self.source.authored_selection_occurrences(expression).len() > 0;
        let lowered = self.lower_node(expression)?;
        // `self` in a domain predicate lowers to the subject the
        // membership supplied. That handle is the subject's own
        // occurrence: stamping the `self` site's span, name or
        // selections onto it would move every later diagnostic
        // about the subject into the domain's declaration.
        if self
            .symbol_substitution
            .is_some_and(|(_, substitution)| substitution == lowered)
        {
            return Ok(lowered);
        }
        if has_selection_occurrences
            && let resolved::expression::ExpressionNode::Call(source_call) =
                self.source.expression(expression)
        {
            let mut own = None;
            if let Some(program) = self.program {
                for occurrence in self.source.authored_selection_occurrences(expression) {
                    let selection = program
                        .authored_declaration_selections()
                        .get(occurrence)
                        .ok_or_else(|| {
                            Diagnostic::error("typing call lost its source selection occurrence")
                                .with_refusal_kind(
                                    diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid,
                                )
                        })?;
                    if selection.kind()
                        != crate::declaration_selection::AuthoredDeclarationSelectionKind::Call
                        || selection.source_span() != source_call.target.source_span()
                    {
                        continue;
                    }
                    if own.is_some_and(|previous| previous != occurrence) {
                        return Err(Diagnostic::error(
                            "typing call has conflicting source-owned Call occurrences",
                        )
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::AuthoredSelectionCustodyInvalid,
                        )
                        .with_source_span(source_call.target.source_span()));
                    }
                    own = Some(occurrence);
                }
            }
            if let Some(occurrence) = own
                && let typed::expression::ExpressionNode::Call(call) =
                    self.target().expression(lowered)
            {
                let selected = call.target_symbol;
                // A generated call owns the occurrence only when
                // the answer the author got is that call's target.
                let owned = if call.build_selection.is_valid() {
                    crate::expressions::call_and_product_selections::bind_generated_call_selection(
                        self.target_trees,
                        occurrence,
                        selected,
                    )?
                } else {
                    !crate::expressions::call_and_product_selections::names_replaced_prelude_operation(
                        self.target_trees,
                        occurrence,
                        selected,
                    )
                };
                if !owned {
                    own = None;
                }
            }
            if let Some(occurrence) = own
                && let typed::expression::ExpressionNode::Call(call) =
                    self.target().expression_mut(lowered)
            {
                call.authored_call_selection = Some(occurrence);
            }
        }
        let source_program = self.program;
        if let typed::expression::ExpressionNode::Call(call) = self.target().expression(lowered) {
            let is_layout_query = call.layout_query.is_some();
            let is_native_code_layout = call.native_code_layout.is_some();
            let is_address_of = source_program.and_then(|program| {
                program
                    .symbols
                    .builtin_function_for_symbol(call.target_symbol)
            }) == Some(symbols::BuiltinFunction::AddressOf)
                && !call.receiver.is_valid()
                && ((call.machine_arguments.is_empty() && call.arguments.len() == 1)
                    || (call.machine_arguments.len() == 1
                        && call.arguments.is_empty()
                        && call.evidence_arguments.is_empty()));
            if is_layout_query {
                let result = self.retain_builtin_type_reference(symbols::BuiltinTypeAtom::U64)?;
                self.target()
                    .set_constructed_value_type_reference(lowered, result);
            }
            if is_native_code_layout {
                let result = crate::expressions::expression::native_code_layout::result_type(
                    self.program,
                    self.target_trees,
                )?;
                self.target()
                    .set_constructed_value_type_reference(lowered, result);
            }
            if is_address_of {
                let result =
                    self.retain_builtin_type_reference(symbols::BuiltinTypeAtom::Address)?;
                self.target()
                    .set_constructed_value_type_reference(lowered, result);
            }
        }
        // Constant evaluation can replace this use with an array literal.
        // Bind its contextual carrier while the source still names the declaration.
        if let Some(program) = self.program
            && let Some(carrier @ TypeReference::FixedArray(_)) =
                super::member_binding::constant_use_type(program, self.source, expression)
        {
            let exposure = self.source.authored_expression_exposure(expression).unwrap_or(
                crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
            );
            let carrier = lower_type_reference_into_trees_with_origins(
                program,
                self.generic_origins,
                self.target_trees,
                carrier,
                exposure,
            )?;
            self.target()
                .set_constructed_value_type_reference(lowered, carrier);
        }
        if self.target().source_span(lowered) == source_text::SourceSpan::default()
            || !matches!(
                self.source.expression(expression),
                resolved::expression::ExpressionNode::Membership(_)
            )
        {
            self.target().set_source_span(lowered, source_span);
        }
        let unresolved_name = self.source.unresolved_name(expression);
        self.target().set_unresolved_name(lowered, unresolved_name);
        if has_selection_occurrences {
            self.target_trees
                .expression_table
                .attach_authored_selection_occurrences(
                    lowered,
                    self.source.authored_selection_occurrences(expression),
                );
        }
        super::member_binding::finalize_authored_member_selection(self.target_trees, lowered)?;
        self.lowered_expressions
            .insert(expression, self.fact_position, lowered);
        let authored = self.source.materialization_source(expression);
        if authored.is_valid() {
            let authored = self.lower_value(authored)?;
            self.target()
                .retain_materialization_source(lowered, authored);
        }
        Ok(lowered)
    }

    fn lower_value(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        let fact_position = self.fact_position;
        self.fact_position = false;
        let lowered = self.lower(expression);
        self.fact_position = fact_position;
        lowered
    }

    fn lower_node(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        let node = self.source.expression(expression);
        let resolved::expression::ExpressionNode::Binary(binary) = node else {
            let result = self.lower_nonbinary_node(expression, node)?;
            if let resolved::expression::ExpressionNode::Call(call) = node
                && !call.lifetime_arguments.is_empty()
            {
                crate::signatures::lexical_context::pin_expression_lifetimes(
                    self.program,
                    self.target_trees,
                    self.source_owner,
                    result,
                    &call.lifetime_arguments,
                )?;
            }
            return Ok(result);
        };
        if binary.policy != numerics::arithmetic::ArithmeticDomain::Exact
            && !self.admits_policy_operators
        {
            return Err(Diagnostic::error(format!(
                "operator `{}{}` is only allowed in machine bodies, contracts, and math definitions",
                binary.operator.display_name(),
                binary.policy.operator_suffix(),
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::PolicyOperatorPositionUnsupported)
            .with_source_span(self.source.source_span(expression)));
        }
        self.lower_binary_node(binary)
    }

    fn lower_binary_node(
        &mut self,
        binary: &resolved::expression::TableBinaryExpression,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        let logical_children = matches!(
            binary.operator,
            resolved::expression::BinaryOperator::And
                | resolved::expression::BinaryOperator::Or
                | resolved::expression::BinaryOperator::Equal
                | resolved::expression::BinaryOperator::NotEqual
        );
        let left = if logical_children {
            self.lower(binary.left)?
        } else {
            self.lower_value(binary.left)?
        };
        let right = if logical_children {
            self.lower(binary.right)?
        } else {
            self.lower_value(binary.right)?
        };
        if matches!(
            self.target_trees.expression_table.expression(left),
            typed::expression::ExpressionNode::TypeExpression(_)
        ) && matches!(
            self.target_trees.expression_table.expression(right),
            typed::expression::ExpressionNode::TypeExpression(_)
        ) {
            self.retain_builtin_type_reference(symbols::BuiltinTypeAtom::Bool)?;
        }
        // A suffixed operator keeps its policy on the node: the
        // operand carrier is not known yet, so preparation types
        // it once the whole program is lowered.
        Ok(self
            .target()
            .insert(typed::expression::ExpressionNode::Binary(
                typed::expression::TableBinaryExpression {
                    left,
                    operator: lower_binary_operator(binary.operator),
                    right,
                    policy: binary.policy,
                    policy_operands: None,
                    negation: binary.negation,
                },
            )))
    }

    fn lower_nonbinary_node(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
        node: &resolved::expression::ExpressionNode,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        match node {
            resolved::expression::ExpressionNode::Block(block) => {
                self.lower_block(expression, *block)
            }
            resolved::expression::ExpressionNode::Match(dispatch) => self.lower_match(*dispatch),
            resolved::expression::ExpressionNode::SavedSubject(saved) => {
                self.lower_saved_subject(*saved)
            }
            resolved::expression::ExpressionNode::ArrayLiteral(values) => {
                let values = self.lower_expression_handle_span(*values)?;
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::ArrayLiteral(values)))
            }
            resolved::expression::ExpressionNode::Atomic(atomic) => {
                if !atomic.result_custody.is_valid_for(atomic.ordering)
                    || (atomic.result_custody.has_structural_result() && atomic.result.is_valid())
                {
                    return Err(Diagnostic::error(
                        "atomic expression result custody does not match its operation axis",
                    )
                    .with_refusal_kind(diagnostics::TypingRefusalKind::AtomicOperationInvalid));
                }
                let value = self.lower_value(atomic.value)?;
                let result = if atomic.result.is_valid() {
                    self.lower_value(atomic.result)?
                } else {
                    typed::expression::ExpressionHandle::invalid()
                };
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Atomic(
                        typed::expression::TableAtomicExpression {
                            value,
                            exchange_operands: None,
                            result,
                            ordering: atomic.ordering,
                            result_custody: atomic.result_custody,
                        },
                    )))
            }
            resolved::expression::ExpressionNode::Binary(_) => {
                unreachable!("binary expressions use the stack-bounded lowering path")
            }
            resolved::expression::ExpressionNode::Boolean(value) => Ok(self
                .target()
                .insert(typed::expression::ExpressionNode::Boolean(*value))),
            resolved::expression::ExpressionNode::Cast(cast) => {
                let value = self.lower_value(cast.value)?;
                let program = self.program.ok_or_else(|| {
                    Diagnostic::error(
                        "cast target type lowering requires the enclosing resolved program",
                    )
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                })?;
                let exposure = self.source.authored_expression_exposure(expression).unwrap_or(
        crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
    );
                let target_type = lower_type_reference_into_trees_with_origins(
                    program,
                    self.generic_origins,
                    self.target_trees,
                    program.child_type_reference(cast.target_type),
                    exposure,
                )?;
                let target_label = lower_name_path_members_into_table(
                    self.source,
                    self.target(),
                    cast.target_label,
                );
                let semantic_domain = lower_name_path_members_into_table(
                    self.source,
                    self.target(),
                    cast.semantic_domain,
                );
                let semantic_domain_arguments = program
                    .child_type_references(cast.semantic_domain_arguments)
                    .iter()
                    .map(|argument| {
                        lower_type_reference_into_trees_with_origins(
                            program,
                            self.generic_origins,
                            self.target_trees,
                            argument,
                            exposure,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let semantic_domain_arguments = self
                    .target_trees
                    .type_reference_table
                    .insert_type_reference_handles(semantic_domain_arguments);
                // A domain entry has no carrier until its run is accounted for.
                if semantic_domain.is_empty()
                    && !cast.form.is_recast()
                    && cast.form.entry().is_none()
                {
                    crate::types::type_reference::retain_arithmetic_result_type(
                        &program.symbols,
                        &mut self.target_trees.type_reference_table,
                        target_type,
                        Some(cast.domain),
                    );
                }
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Cast(
                        typed::expression::TableCastExpression {
                            value,
                            target_type,
                            operand_type: Default::default(),
                            recast_storage_type: Default::default(),
                            result_type: typed::types::TypeReferenceHandle::invalid(),
                            target_label,
                            domain: cast.domain,
                            semantic_domain,
                            semantic_domain_arguments,
                            semantic_domain_symbol: cast.semantic_domain_symbol,
                            semantic_domain_id: semantic_vocabulary::SemanticDomainId::NULL,
                            form: cast.form,
                        },
                    )))
            }
            resolved::expression::ExpressionNode::Call(call) => {
                if let Some(program) = self.program
                    && let Some(operation) = crate::expressions::atomic_calls::select_expression(
                        program,
                        self.source,
                        call,
                    )?
                {
                    let receiver = self.lower_value(operation.receiver)?;
                    let mut operands = [typed::expression::ExpressionHandle::invalid(); 2];
                    let operand_count = operation.operands.len();
                    debug_assert!(operand_count <= operands.len());
                    for (slot, operand) in operands.iter_mut().zip(operation.operands.iter()) {
                        *slot = self.lower_value(*operand)?;
                    }
                    let event = operation.value(
                        &mut self.target_trees.expression_table,
                        receiver,
                        &operands[..operand_count],
                    )?;
                    operation.publish(
                        self.target_trees,
                        event,
                        self.source.authored_selection_occurrences(expression),
                    )?;
                    return Ok(event);
                }
                if crate::expressions::runtime_callables::callee_is_value(
                    self.program,
                    self.source,
                    call.callee,
                ) {
                    let callee = self.lower_value(call.callee)?;
                    let arguments = self.lower_expression_handle_span(call.arguments)?;
                    let occurrences = if call.machine_arguments.is_empty() {
                        Vec::new()
                    } else {
                        self.source
                            .authored_selection_occurrences(expression)
                            .collect::<Vec<_>>()
                    };
                    let machine_arguments = crate::signatures::lexical_context::call_arguments(
                        self.program,
                        self.target_trees,
                        self.source_owner,
                        self.source.authored_expression_exposure(expression),
                        symbols::SymbolHandle::invalid(),
                        &call.machine_arguments,
                        &occurrences,
                    )?;
                    let evidence_arguments = if call.evidence_arguments.is_empty() {
                        Box::default()
                    } else {
                        call.evidence_arguments.iter().map(lower_name).collect()
                    };
                    return Ok(self
                        .target()
                        .insert(typed::expression::ExpressionNode::Call(Box::new(
                            typed::expression::TableCallExpression {
                                runtime_call: Some(typed::callable_values::RuntimeCallBinding {
                                    callee,
                                    contract: Default::default(),
                                }),
                                target: lower_name(&call.target),
                                machine_arguments,
                                arguments,
                                evidence_arguments,
                                operational_acknowledgement: call.operational_acknowledgement,
                                ..Default::default()
                            },
                        ))));
                }
                if !call.receiver.is_valid()
                    && call.target.as_str() == symbols::BuiltinFunction::IntegerEmbed.name()
                    && self.program.is_some_and(|program| {
                        program
                            .symbols
                            .builtin_function_for_symbol(call.target_symbol)
                            == Some(symbols::BuiltinFunction::IntegerEmbed)
                    })
                {
                    self.retain_builtin_type_reference(symbols::BuiltinTypeAtom::Int)?;
                }
                if call.callback_result_relation.is_valid() {
                    if !self.proof_context {
                        return Err(Diagnostic::error(
                            "a callback result relation `F::ensures(...)` is proof-only and cannot appear in a runtime value expression",
                        )
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::ProofOnlyInRuntimePosition,
                        ));
                    }
                    if !call.machine_arguments.is_empty() || !call.evidence_arguments.is_empty() {
                        return Err(Diagnostic::error(
                            "a callback result relation `F::ensures(...)` accepts only value arguments and its result subject",
                        )
                        .with_refusal_kind(
                            diagnostics::TypingRefusalKind::ProofOnlyInRuntimePosition,
                        ));
                    }
                }
                if let Some(program) = self.program
                    && is_proposition_call_target(&program.symbols, call.target_symbol)
                    && !self.proof_context
                {
                    return Err(Diagnostic::error(
                        "a proposition application is proof-only and cannot appear in a runtime value expression",
                    )
                    .with_refusal_kind(
                        diagnostics::TypingRefusalKind::ProofOnlyInRuntimePosition,
                    ));
                }
                if let Some(program) = self.program {
                    let facet = crate::expressions::product_selections::test_group_facet(
                        program,
                        self.source,
                        call.receiver,
                        call.target_symbol,
                        call.target.as_str(),
                        call.arguments.len(),
                    );
                    let namespace = if let Some(build) = facet {
                        build
                    } else if call.receiver.is_valid() {
                        match self.source.expression(call.receiver) {
                            resolved::expression::ExpressionNode::Name(path) => path.symbol,
                            _ => symbols::SymbolHandle::invalid(),
                        }
                    } else {
                        symbols::SymbolHandle::invalid()
                    };
                    let query_arguments = self.source.expression_handles(call.arguments);
                    let query_operand = match query_arguments {
                        [operand] => Some(*operand),
                        _ => None,
                    };
                    if call.machine_arguments.is_empty()
                        && call.evidence_arguments.is_empty()
                        && let Some(request) =
                            crate::expressions::product_queries::description_request(
                                program,
                                self.target_trees,
                                self.source,
                                call.target_symbol,
                                call.receiver.is_valid().then_some(namespace),
                                query_operand,
                                self.source.source_span(expression),
                            )?
                    {
                        let query = crate::expressions::build_selections::lower(
                            program,
                            self.target_trees,
                            request.request,
                            request.inputs,
                            self.source_owner,
                            Vec::new(),
                            call.operational_acknowledgement,
                        )?;
                        let typed::expression::ExpressionNode::Call(generated) =
                            self.target_trees.expression_table.expression(query)
                        else {
                            unreachable!()
                        };
                        let selected = generated.target_symbol;
                        self.finalize_generated_call_selection(expression, selected)?;
                        return Ok(query);
                    }
                    if let Some(operation) = crate::expressions::product_queries::operation(
                        program,
                        call.target_symbol,
                        call.receiver.is_valid().then_some(namespace),
                    ) {
                        if !call.machine_arguments.is_empty() || !call.evidence_arguments.is_empty()
                        {
                            return Err(Diagnostic::error(
                                "Product queries accept only their ordinary value arguments",
                            )
                            .with_refusal_kind(
                                diagnostics::TypingRefusalKind::BuildSelectionInvalid,
                            ));
                        }
                        let arguments = self
                            .source
                            .expression_handles(call.arguments)
                            .to_vec()
                            .into_iter()
                            .map(|argument| self.lower_value(argument))
                            .collect::<Result<Vec<_>, Diagnostic>>()?;
                        let selected = operation.target;
                        let query = crate::expressions::product_queries::lower(
                            program,
                            self.target_trees,
                            operation,
                            arguments,
                            self.source.source_span(expression),
                            call.operational_acknowledgement,
                        )?;
                        self.finalize_generated_call_selection(expression, selected)?;
                        return Ok(query);
                    }
                    if let Some(request) = crate::expressions::product_selections::request(
                        program,
                        self.target_trees,
                        self.source.authored_expression_exposure(expression),
                        &self
                            .source
                            .authored_selection_occurrences(expression)
                            .collect::<Vec<_>>(),
                        namespace,
                        call.target_symbol,
                        call.target.as_str(),
                        &call.machine_arguments,
                        call.arguments.len() + usize::from(facet.is_some()),
                        call.evidence_arguments.len(),
                        self.source.source_span(expression),
                    )? {
                        let arguments = match facet {
                            Some(_) => vec![call.receiver],
                            None => self.source.expression_handles(call.arguments).to_vec(),
                        }
                        .into_iter()
                        .map(|argument| self.lower_value(argument))
                        .collect::<Result<Vec<_>, Diagnostic>>()?;
                        return crate::expressions::build_selections::lower(
                            program,
                            self.target_trees,
                            request.request,
                            request.inputs,
                            self.source_owner,
                            arguments,
                            call.operational_acknowledgement,
                        );
                    }
                }
                let quotient_operation = self.lower_quotient_operation_request(call)?;
                let private_layout_operation = self.lower_private_layout_operation_request(call)?;
                let installed_interrupt_operation =
                    crate::expressions::installed_interrupts::lower_request(
                        self.program,
                        self.target_trees,
                        self.source.authored_expression_exposure(expression),
                        &self
                            .source
                            .authored_selection_occurrences(expression)
                            .collect::<Vec<_>>(),
                        call.target_symbol,
                        &call.machine_arguments,
                    )?;
                let layout_query = self.lower_data_layout_query(expression, call)?;
                let native_code_layout = if self.program.and_then(|program| {
                    program
                        .symbols
                        .builtin_function_for_symbol(call.target_symbol)
                }) == Some(symbols::BuiltinFunction::CodeLayout)
                    && !call.receiver.is_valid()
                {
                    Some(lower_request(
                        self.program,
                        self.target_trees,
                        self.source.authored_expression_exposure(expression),
                        &call.machine_arguments,
                        call.arguments.len(),
                        call.evidence_arguments.len(),
                    )?)
                } else {
                    None
                };
                let receiver =
                    if quotient_operation.is_some() || call.callback_result_relation.is_valid() {
                        typed::expression::ExpressionHandle::invalid()
                    } else {
                        self.lower_optional(call.receiver)?
                    };
                let arguments = self.lower_expression_handle_span(call.arguments)?;
                let target_symbol = if !call.target_symbol.is_valid() {
                    self.program
                        .map(|program| {
                            let declared = super::declared_receiver_method_target(
                                program,
                                self.source,
                                call.receiver,
                                &call.target,
                            );
                            if declared.is_valid() {
                                return declared;
                            }
                            crate::expressions::call_results::computed_receiver_method_target(
                                program,
                                &self.target_trees.expression_table,
                                receiver,
                                &call.target,
                            )
                        })
                        .unwrap_or_default()
                } else {
                    call.target_symbol
                };
                if !call.target_symbol.is_valid()
                    && target_symbol.is_valid()
                    && let Some(program) = self.program
                    && {
                        let owner_symbol = program.symbols.get(target_symbol).parent;
                        if let Some(machine) = program.machines.unique_by_symbol(owner_symbol) {
                            machine.has_structural_type_equations
                        } else if program.machines.by_symbol(owner_symbol).is_some() {
                            program.machines.iter().any(|machine| {
                                machine.has_structural_type_equations
                                    && machine.symbol == owner_symbol
                            })
                        } else {
                            false
                        }
                    }
                {
                    return Err(Diagnostic::error(
                        "late-selected receiver method retains an undischarged structural type equation; use a closed explicitly selected receiver",
                    )
                    .with_refusal_kind(
                        diagnostics::TypingRefusalKind::LateSelectedMethodEquationUnsolved,
                    )
                    .with_source_span(call.target.source_span()));
                }
                let machine_arguments = if private_layout_operation.is_some()
                    || quotient_operation.is_some()
                    || layout_query.is_some()
                    || native_code_layout.is_some()
                {
                    Box::default()
                } else {
                    let authored_arguments = if installed_interrupt_operation.is_some() {
                        &call.machine_arguments[2..]
                    } else {
                        &call.machine_arguments
                    };
                    let occurrences = if authored_arguments.is_empty() {
                        Vec::new()
                    } else {
                        self.source
                            .authored_selection_occurrences(expression)
                            .collect::<Vec<_>>()
                    };
                    crate::signatures::lexical_context::call_arguments(
                        self.program,
                        self.target_trees,
                        self.source_owner,
                        self.source.authored_expression_exposure(expression),
                        target_symbol,
                        authored_arguments,
                        &occurrences,
                    )?
                };
                let requirement_application = if call.requirement_application.is_valid() {
                    let program = self.program.ok_or_else(|| {
                        Diagnostic::error(
                            "an applied requirement call requires its resolved program",
                        )
                        .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                    })?;
                    lower_type_reference_into_trees_with_origins(
                        program,
                        self.generic_origins,
                        self.target_trees,
                        program.child_type_reference(call.requirement_application),
                        self.source.authored_expression_exposure(expression),
                    )?
                } else {
                    typed::types::TypeReferenceHandle::invalid()
                };
                let evidence_arguments = if call.evidence_arguments.is_empty() {
                    Box::default()
                } else {
                    call.evidence_arguments.iter().map(lower_name).collect()
                };
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Call(Box::new(
                        typed::expression::TableCallExpression {
                            authored_operator: None,
                            runtime_call: None,
                            authored_call_selection: None,
                            authored_call_binding: call.authored_call_binding,
                            authored_machine_application: Default::default(),
                            exact_coercion_target: typed::types::TypeReferenceHandle::invalid(),
                            requirement_application,
                            receiver,
                            target_symbol,
                            target: lower_name(&call.target),
                            static_machine_parameter: symbols::SymbolHandle::invalid(),
                            callback_result_relation: call.callback_result_relation,
                            static_requirement_dispatch: None,
                            machine_arguments,
                            quotient_operation: quotient_operation.map(Box::new),
                            private_layout_operation: private_layout_operation.map(Box::new),
                            installed_interrupt_operation: installed_interrupt_operation
                                .map(Box::new),
                            layout_query: layout_query.map(Box::new),
                            native_code_layout: native_code_layout.map(Box::new),
                            build_selection: Default::default(),
                            arguments,
                            evidence_arguments,
                            operational_acknowledgement: call.operational_acknowledgement,
                        },
                    ))))
            }
            resolved::expression::ExpressionNode::UndeterminedNaN(format) => Ok(self
                .target()
                .insert(typed::expression::ExpressionNode::UndeterminedNaN(*format))),
            resolved::expression::ExpressionNode::Float(value) => {
                if let Some(format) = value.landing() {
                    self.retain_builtin_type_reference(
                        crate::types::typing_queries::float_literal_atom(format),
                    )?;
                }
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Float(value.clone())))
            }
            resolved::expression::ExpressionNode::Indexed(indexed) => {
                let collection = self.lower_value(indexed.collection)?;
                let index = self.lower_value(indexed.index)?;
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Indexed(
                        typed::expression::TableIndexedExpression { collection, index },
                    )))
            }
            resolved::expression::ExpressionNode::Integer(value) => {
                if let Some(landing) = value.landing() {
                    /*
                        numeric_values.md, "Literal landing and
                        destinations": "A suffix lands its literal
                        at that occurrence", and integer landing
                        requires the "destination range where
                        bounded". `1i1` and `8192u13` name a value
                        their own carrier does not hold, whatever
                        policy the surrounding operation selects.
                    */
                    if let numeric_literals::LandedIntegerType::Fixed(carrier) = landing.landed_type
                        && !value
                            .value_bignum()
                            .is_some_and(|exact| carrier.admits(&exact))
                    {
                        return Err(Diagnostic::error(format!(
                            "integer literal `{}` is outside `{carrier}`: a suffix \
                             lands the literal in that type, which does not hold \
                             this value",
                            value.canonical_spelling().as_str(),
                        ))
                        .with_refusal_kind(diagnostics::TypingRefusalKind::IntegerLiteralOutOfRange)
                        .with_source_span(self.source.source_span(expression)));
                    }
                    self.retain_builtin_type_reference(typed::types::builtin_type_atom(
                        landing.landed_type,
                    ))?;
                }
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Integer(value.clone())))
            }
            resolved::expression::ExpressionNode::Membership(membership) => {
                self.lower_membership_expression(expression, membership)
            }
            resolved::expression::ExpressionNode::Member(member) if member.position.is_some() => {
                let field = self.positional_member(member, expression)?;
                let selection = typed::expression::MemberSelection::Field(field.0);
                let receiver = self.lower_value(member.receiver)?;
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Member(
                        typed::expression::TableMemberExpression {
                            receiver,
                            selection,
                            member: field.1,
                            case_variant: None,
                        },
                    )))
            }
            resolved::expression::ExpressionNode::Member(member) => {
                let (mut selection, case_variant) =
                    super::member_binding::selected_member(self.program, self.source, member)?;
                if selection == typed::expression::MemberSelection::Unresolved
                    && case_variant.is_none()
                    && let Some(program) = self.program
                    && let Some(field) = self
                        .types_at(program, member.receiver)
                        .projection_field(member)?
                {
                    selection = typed::expression::MemberSelection::Field(field);
                }
                if matches!(
                    selection,
                    typed::expression::MemberSelection::CollectionMeasure(
                        CollectionMeasure::Length
                    )
                ) {
                    self.retain_builtin_type_reference(symbols::BuiltinTypeAtom::U64)?;
                }
                let receiver = self.lower_value(member.receiver)?;
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Member(
                        typed::expression::TableMemberExpression {
                            receiver,
                            selection,
                            member: lower_name(&member.member),
                            case_variant: case_variant.as_ref().map(lower_name),
                        },
                    )))
            }
            resolved::expression::ExpressionNode::Borrow(expression) => {
                let target = self.lower_value(expression.target)?;
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Borrow(
                        typed::expression::TableBorrowExpression {
                            target,
                            access: expression.access,
                        },
                    )))
            }
            resolved::expression::ExpressionNode::RequirementBinding(binding) => {
                self.lower_requirement_binding_expression(expression, binding)
            }
            resolved::expression::ExpressionNode::Name(path) => {
                if self.program.is_some_and(|program| {
                    program.symbols.builtin_type_member(path.symbol)
                        == Some(symbols::BuiltinTypeMember::AddressBound)
                }) {
                    self.retain_builtin_type_reference(symbols::BuiltinTypeAtom::Int)?;
                }
                if let Some(program) = self.program
                    && program.symbols.get(path.symbol).kind == symbols::SymbolKind::Variant
                {
                    self.retain_data_type_reference(program.symbols.get(path.symbol).parent);
                }
                if let Some((symbol, substitution)) = self.symbol_substitution
                    && symbol.is_valid()
                    && path.symbol == symbol
                    && path.head_symbol == symbol
                    && path.members.count() == 1
                    && !path.static_application.is_valid()
                    && self.source.name_path_member_symbols(path.member_symbols) == [symbol]
                {
                    return Ok(substitution);
                }
                let static_application = if path.static_application.is_valid() {
                    let selected = self
                        .source
                        .static_member(path.static_application)
                        .ok_or_else(|| {
                            Diagnostic::error("declaration path lost its owned static application")
                                .with_refusal_kind(
                                    diagnostics::TypingRefusalKind::TypingStateDefect,
                                )
                        })?;
                    let selected = lower_static_machine_argument_with_occurrences(
                        self.program,
                        self.target_trees,
                        self.source.authored_expression_exposure(expression),
                        selected,
                        &self
                            .source
                            .authored_selection_occurrences(expression)
                            .collect::<Vec<_>>(),
                    )?;
                    // An uninvoked data application already has its complete
                    // type reference. Publish it as a type operand while it
                    // still has the constructor's source and substitutions.
                    if selected.type_reference.is_valid()
                        && !selected.symbol.is_valid()
                        && selected.application.is_none()
                        && selected.const_literal.is_none()
                        && selected.evidence_projection.is_none()
                    {
                        return Ok(self.target().insert(
                            typed::expression::ExpressionNode::TypeExpression(
                                selected.type_reference,
                            ),
                        ));
                    }
                    self.target().insert_static_member(selected)
                } else {
                    arena::Handle::invalid()
                };
                let mut lowered =
                    lower_table_name_path_node_into_table(self.source, self.target(), path);
                lowered.static_application = static_application;
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Name(lowered)))
            }
            resolved::expression::ExpressionNode::Range(range) => {
                let start = self.lower_optional(range.start)?;
                let end = self.lower_optional(range.end)?;
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Range(
                        typed::expression::TableRangeExpression {
                            start,
                            end,
                            end_inclusive: range.end_inclusive,
                        },
                    )))
            }
            resolved::expression::ExpressionNode::StructLiteral(struct_literal) => {
                let application_type =
                    self.lower_application_type(struct_literal.application_type, expression)?;

                self.retain_data_type_reference(struct_literal.type_symbol);
                let omitted = self.nullary_erased_initializers(struct_literal);
                let mut fields = self.lower_struct_literal_field_span(struct_literal.fields)?;
                for initializer in omitted {
                    let value = self.synthesize_nullary_initializer(&initializer);
                    self.target().push_struct_field(
                        &mut fields,
                        typed::expression::TableStructLiteralField {
                            name: lower_name(&initializer.field_name),
                            field_symbol: initializer.field_symbol,
                            value,
                        },
                    );
                }
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::StructLiteral(
                        typed::expression::TableStructLiteral {
                            package: None,
                            zero_omitted_fields: struct_literal.zero_omitted_fields,
                            application_type,
                            type_name: lower_name(&struct_literal.type_name),
                            type_symbol: struct_literal.type_symbol,
                            case_name: struct_literal.case_name.as_ref().map(lower_name),
                            case_symbol: struct_literal.case_symbol,
                            fields,
                        },
                    )))
            }
            resolved::expression::ExpressionNode::String(value) => {
                let literal = self
                    .target()
                    .insert(typed::expression::ExpressionNode::String(value.clone()));
                let element = self.retain_builtin_type_reference(symbols::BuiltinTypeAtom::U8)?;
                if element.is_valid() {
                    let types = &mut self.target_trees.type_reference_table;
                    let referee = types.insert(typed::types::TypeReferenceNode::Slice {
                        element_type: element,
                    });
                    let view = types.insert(typed::types::TypeReferenceNode::Reference {
                        referee,
                        access: language_core::ReferenceAccess::Shared,
                        lifetime: None,
                    });
                    self.target()
                        .set_constructed_value_type_reference(literal, view);
                }
                Ok(literal)
            }
            resolved::expression::ExpressionNode::Unary(unary) => {
                let operand = if unary.operator == resolved::expression::UnaryOperator::LogicalNot {
                    self.lower(unary.operand)?
                } else {
                    self.lower_value(unary.operand)?
                };
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::Unary(
                        typed::expression::TableUnaryExpression {
                            operator: lower_unary_operator(unary.operator),
                            operand,
                        },
                    )))
            }
            resolved::expression::ExpressionNode::TypeExpression(type_reference) => {
                let program = self.program.ok_or_else(|| {
                    Diagnostic::error("static type operand requires its resolved program")
                        .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                })?;
                let exposure = self.source.authored_expression_exposure(expression).unwrap_or(
        crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
    );
                let reference = lower_type_reference_into_trees_with_origins(
                    program,
                    self.generic_origins,
                    self.target_trees,
                    program.child_type_reference(*type_reference),
                    exposure,
                )?;
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::TypeExpression(reference)))
            }
            resolved::expression::ExpressionNode::ZeroValue(type_reference) => {
                let program = self.program.ok_or_else(|| {
                    Diagnostic::error(
                        "zero-value type lowering requires the enclosing resolved program",
                    )
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                })?;
                if let Some(quotient) = quotient_zero_value_target(
                    program,
                    program.child_type_reference(*type_reference),
                ) {
                    return Err(Diagnostic::error(format!(
                        "`zero_value::<{quotient}>()` cannot construct a quotient value because quotients are opaque and have no default representative; use a named lifted operation instead"
                    ))
                    .with_refusal_kind(diagnostics::TypingRefusalKind::QuotientOperationInvalid));
                }
                let exposure = self.source.authored_expression_exposure(expression).unwrap_or(
        crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
    );
                let type_reference = lower_type_reference_into_trees_with_origins(
                    program,
                    self.generic_origins,
                    self.target_trees,
                    program.child_type_reference(*type_reference),
                    exposure,
                )?;
                Ok(self
                    .target()
                    .insert(typed::expression::ExpressionNode::ZeroValue(type_reference)))
            }
        }
    }

    fn lower_quotient_operation_request(
        &mut self,
        call: &resolved::expression::TableCallExpression,
    ) -> Result<Option<typed::expression::QuotientOperationRequest>, Diagnostic> {
        let Some(program) = self.program else {
            return Ok(None);
        };
        let Some(function) = program
            .symbols
            .builtin_function_for_symbol(call.target_symbol)
        else {
            return Ok(None);
        };
        let kind = match function {
            symbols::BuiltinFunction::QuotientLift => {
                typed::expression::QuotientOperationKind::Lift
            }
            symbols::BuiltinFunction::QuotientDefine => {
                typed::expression::QuotientOperationKind::Define
            }
            _ => return Ok(None),
        };
        if call.receiver.is_valid() {
            return Err(Diagnostic::error(
                "a quotient operation selects a static declaration, not a runtime receiver",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::QuotientOperationInvalid));
        }
        let operation_name = function.name();
        let (representative_operation, selected_theorems) =
            call.machine_arguments.split_first().ok_or_else(|| {
                Diagnostic::error(format!(
                    "`{operation_name}` requires a representative operation and its theorem proof",
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::QuotientOperationInvalid)
            })?;
        let expected_theorem_count = match kind {
            typed::expression::QuotientOperationKind::Define => 1,
            typed::expression::QuotientOperationKind::Lift => {
                if selected_theorems.len() == 1 || selected_theorems.len() == 2 {
                    selected_theorems.len()
                } else {
                    return Err(Diagnostic::error(
                        "`Quotient::lift` requires arguments `F, Congruence` or `F, Congruence, Transport` in order",
                    )
                    .with_refusal_kind(diagnostics::TypingRefusalKind::QuotientOperationInvalid));
                }
            }
        };
        if selected_theorems.len() != expected_theorem_count {
            return Err(Diagnostic::error(
                "`Quotient::define` requires exactly `F, Congruence`; forward transport is not a `define` role",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::QuotientOperationInvalid));
        }
        if representative_operation.const_literal.is_some()
            || representative_operation.evidence_projection.is_some()
            || !representative_operation.symbol.is_valid()
            || program.symbols.get(representative_operation.symbol).kind
                != symbols::SymbolKind::State
        {
            return Err(Diagnostic::error(format!(
                "the first static argument to `{operation_name}` must resolve exactly to a representative machine entry",
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::QuotientOperationInvalid));
        }
        for (position, selected_theorem) in selected_theorems.iter().enumerate() {
            if selected_theorem.const_literal.is_some()
                || selected_theorem.evidence_projection.is_some()
                || !selected_theorem.symbol.is_valid()
                || program.symbols.get(selected_theorem.symbol).kind != symbols::SymbolKind::State
            {
                return Err(Diagnostic::error(format!(
                    "theorem argument {} to `{operation_name}` must name a single resultless theorem machine",
                    position + 2,
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::QuotientOperationInvalid));
            }
        }

        let theorem_evidence = selected_theorems
            .iter()
            .enumerate()
            .map(|(position, selected)| {
                Ok(typed::expression::QuotientTheoremSelection {
                    role: if position == 0 {
                        typed::expression::QuotientTheoremRole::Congruence
                    } else {
                        typed::expression::QuotientTheoremRole::ForwardPreconditionTransport
                    },
                    application: lower_static_machine_argument(
                        self.program,
                        self.target_trees,
                        None,
                        selected,
                    )?,
                })
            })
            .collect::<Result<Vec<_>, Diagnostic>>()?
            .into_boxed_slice();

        Ok(Some(typed::expression::QuotientOperationRequest {
            kind,
            representative_operation: lower_static_machine_argument(
                self.program,
                self.target_trees,
                None,
                representative_operation,
            )?,
            theorem_evidence,
        }))
    }

    fn lower_private_layout_operation_request(
        &mut self,
        call: &resolved::expression::TableCallExpression,
    ) -> Result<Option<typed::expression::PrivateLayoutOperationRequest>, Diagnostic> {
        let Some(program) = self.program else {
            return Ok(None);
        };
        if !call.target_symbol.is_valid()
            || program.symbols.get(call.target_symbol).kind != symbols::SymbolKind::State
        {
            return Ok(None);
        }
        let owner = program.symbols.get(call.target_symbol).parent;
        if program.symbols.sealed_intrinsic(owner)
            != Some(language_core::sealed_intrinsics::SealedIntrinsic::PrivateLayoutPlacement)
        {
            return Ok(None);
        }
        let [selected_slot] = call.machine_arguments.as_ref() else {
            return Err(Diagnostic::error(
                "`layout_plan_place_private` requires exactly one static argument naming one exact conformance",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::LayoutQueryInvalid));
        };
        if selected_slot.const_literal.is_some()
            || selected_slot.evidence_projection.is_some()
            || !selected_slot.symbol.is_valid()
            || program.symbols.get(selected_slot.symbol).kind != symbols::SymbolKind::Conformance
        {
            return Err(Diagnostic::error(
                "the static argument to `layout_plan_place_private` must resolve exactly to one named conformance; slot discovery is not permitted",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::LayoutQueryInvalid));
        }
        Ok(Some(typed::expression::PrivateLayoutOperationRequest {
            selected_slot: lower_static_machine_argument(
                self.program,
                self.target_trees,
                None,
                selected_slot,
            )?,
        }))
    }

    fn lower_data_layout_query(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
        call: &resolved::expression::TableCallExpression,
    ) -> Result<Option<typed::expression::DataLayoutQueryRequest>, Diagnostic> {
        let Some(kind) = language_core::data_layout_queries::DataLayoutQueryKind::from_target_name(
            call.target.as_str(),
        ) else {
            return Ok(None);
        };
        if call.target_symbol.is_valid() || call.receiver.is_valid() {
            return Ok(None);
        }
        let spelling = kind.target_name();
        if kind == language_core::data_layout_queries::DataLayoutQueryKind::Alignment
            && call.arguments.len() == 1
            && call.machine_arguments.is_empty()
        {
            return Ok(Some(
                typed::expression::DataLayoutQueryRequest::LocationAlignment,
            ));
        }
        if !call.arguments.is_empty() {
            return Err(Diagnostic::error(format!(
                "`{spelling}` takes no value arguments; the queried type is its single `<T>` operand"
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::LayoutQueryInvalid)
            .with_source_span(call.target.source_span()));
        }
        let [operand] = call.machine_arguments.as_ref() else {
            return Err(Diagnostic::error(format!(
                "`{spelling}` requires exactly one static type argument, `{spelling}<T>()`"
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::LayoutQueryInvalid)
            .with_source_span(call.target.source_span()));
        };
        if operand.const_literal.is_some() || operand.evidence_projection.is_some() {
            return Err(Diagnostic::error(format!(
                "the static argument to `{spelling}` must be a type, not a value or evidence term"
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::LayoutQueryInvalid)
            .with_source_span(call.target.source_span()));
        }
        let mut lowered = lower_static_machine_argument(
            self.program,
            self.target_trees,
            self.source.authored_expression_exposure(expression),
            operand,
        )?;
        if !lowered.type_reference.is_valid() {
            let operand_kind = self
                .program
                .filter(|_| operand.symbol.is_valid())
                .map(|program| program.symbols.get(operand.symbol).kind);
            if matches!(
                operand_kind,
                Some(
                    symbols::SymbolKind::Data
                        | symbols::SymbolKind::BuiltinType
                        | symbols::SymbolKind::TypeParameter
                )
            ) {
                lowered.type_reference = self
                    .target_trees
                    .static_operand_type_reference(&lowered)
                    .map_err(|reason| {
                        Diagnostic::error(format!(
                            "`{spelling}` cannot form its type operand: {reason}"
                        ))
                        .with_refusal_kind(diagnostics::TypingRefusalKind::LayoutQueryInvalid)
                        .with_source_span(call.target.source_span())
                    })?;
            } else {
                return Err(Diagnostic::error(match operand_kind {
                    Some(symbols::SymbolKind::Machine | symbols::SymbolKind::State) => {
                        format!(
                            "`{spelling}` takes a data type; a machine declaration is not a data carrier"
                        )
                    }
                    Some(
                        symbols::SymbolKind::Proposition
                        | symbols::SymbolKind::PropositionParameter
                        | symbols::SymbolKind::MathematicalDefinition
                        | symbols::SymbolKind::Trait
                        | symbols::SymbolKind::Conformance,
                    ) => {
                        format!(
                            "`{spelling}` takes a data carrier; a proof-only declaration owns no layout"
                        )
                    }
                    _ => format!("`{spelling}` requires a resolved data type operand"),
                })
                .with_refusal_kind(diagnostics::TypingRefusalKind::LayoutQueryInvalid)
                .with_source_span(call.target.source_span()));
            }
        }
        Ok(Some(typed::expression::DataLayoutQueryRequest::Type {
            kind,
            operand: lowered,
        }))
    }

    fn lower_optional(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        if !expression.is_valid() {
            return Ok(typed::expression::ExpressionHandle::invalid());
        }

        self.lower_value(expression)
    }

    fn lower_expression_handle_span(
        &mut self,
        expressions: arena::HandleSpan<resolved::expression::ExpressionHandle>,
    ) -> Result<arena::HandleSpan<typed::expression::ExpressionHandle>, Diagnostic> {
        let lowered = self
            .source
            .expression_handles(expressions)
            .iter()
            .copied()
            .map(|expression| self.lower_value(expression))
            .collect::<Result<Vec<_>, _>>()?;

        Ok(self.target().insert_expression_handles(lowered))
    }

    fn lower_struct_literal_field_span(
        &mut self,
        fields: arena::HandleSpan<resolved::expression::TableStructLiteralField>,
    ) -> Result<arena::HandleSpan<typed::expression::TableStructLiteralField>, Diagnostic> {
        let lowered = self
            .source
            .struct_fields(fields)
            .iter()
            .map(|field| {
                let value = self.lower_value(field.value)?;
                Ok(typed::expression::TableStructLiteralField {
                    name: lower_name(&field.name),
                    field_symbol: field.field_symbol,
                    value,
                })
            })
            .collect::<Result<Vec<_>, Diagnostic>>()?;

        Ok(self.target().insert_struct_fields(lowered))
    }

    fn nullary_erased_initializers(
        &self,
        literal: &resolved::expression::TableStructLiteral,
    ) -> Vec<NullaryErasedInitializer> {
        let Some(program) = self.program else {
            return Vec::new();
        };
        let Some(holder) = program
            .data_definitions
            .symbol_position(literal.type_symbol)
            .and_then(|(position, duplicate)| {
                if !duplicate {
                    let definition = &program.data_definitions[position as usize];
                    (definition.supply_mode == language_core::DataSupplyMode::CheckedShape)
                        .then_some(definition)
                } else {
                    program.data_definitions.iter().find(|definition| {
                        definition.symbol == literal.type_symbol
                            && definition.supply_mode == language_core::DataSupplyMode::CheckedShape
                    })
                }
            })
        else {
            return Vec::new();
        };
        let authored = self.source.struct_fields(literal.fields);
        let mut initializers = Vec::new();
        // Holder genericity does not make an independently concrete evidence
        // field ambiguous. Each erased field must still name the nongeneric,
        // accessible unique nullary declaration accepted below. Open or
        // applied evidence types still supply no implicit inhabitance.
        let mut consider_field = |field: &resolved::data::DataField| {
            if !field.relevance.is_erased()
                || authored.iter().any(|authored| authored.name == field.name)
            {
                return;
            }
            let Some(evidence) = resolved_data_definition_for_type(program, &field.type_reference)
            else {
                return;
            };
            if evidence.supply_mode != language_core::DataSupplyMode::CheckedShape
                || !evidence.symbol.is_valid()
                || !evidence.type_parameters.is_empty()
                || evidence.name.as_str().contains('<')
                || program
                    .data_members(evidence.members)
                    .iter()
                    .any(|member| matches!(member, resolved::data::DataMember::Field(_)))
            {
                return;
            }
            let mut nullary = program
                .data_members(evidence.members)
                .iter()
                .filter_map(|member| match member {
                    resolved::data::DataMember::Variant(variant)
                        if variant.payload.is_empty() && variant.symbol.is_valid() =>
                    {
                        Some(variant)
                    }
                    _ => None,
                });
            let Some(variant) = nullary.next() else {
                return;
            };
            if nullary.next().is_some() {
                return;
            }
            initializers.push(NullaryErasedInitializer {
                field_name: field.name.clone(),
                field_symbol: field.symbol,
                type_name: evidence.name.clone(),
                type_symbol: evidence.symbol,
                variant_name: variant.name.clone(),
                variant_symbol: variant.symbol,
            });
        };
        for member in program.data_members(holder.members) {
            match member {
                resolved::data::DataMember::Field(field) => consider_field(field),
                resolved::data::DataMember::Variant(variant)
                    if literal.case_symbol == Some(variant.symbol) =>
                {
                    for field in program.data_payload_fields(variant.payload) {
                        consider_field(field);
                    }
                }
                resolved::data::DataMember::Variant(_) => {}
            }
        }
        initializers
    }

    fn synthesize_nullary_initializer(
        &mut self,
        initializer: &NullaryErasedInitializer,
    ) -> typed::expression::ExpressionHandle {
        let mut members = arena::HandleSpan::empty();
        let mut member_symbols = arena::HandleSpan::empty();
        self.target()
            .push_name_path_member(&mut members, lower_name(&initializer.type_name));
        self.target()
            .push_name_path_member_symbol(&mut member_symbols, initializer.type_symbol);
        self.target()
            .push_name_path_member(&mut members, lower_name(&initializer.variant_name));
        self.target()
            .push_name_path_member_symbol(&mut member_symbols, initializer.variant_symbol);
        self.target()
            .insert(typed::expression::ExpressionNode::Name(
                typed::expression::TableNamePath::new(
                    members,
                    member_symbols,
                    initializer.type_symbol,
                    initializer.variant_symbol,
                ),
            ))
    }

    pub(crate) fn lower_application_type(
        &mut self,
        application: arena::Handle<resolved::types::TypeReference>,
        source_expression: resolved::expression::ExpressionHandle,
    ) -> Result<typed::types::TypeReferenceHandle, Diagnostic> {
        if !application.is_valid() {
            return Ok(Default::default());
        }
        let program = self.program.ok_or_else(|| {
            Diagnostic::error("constructor application has no declaration context")
                .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
        })?;
        crate::types::type_reference::lower_declared_operand(
            program,
            self.target_trees,
            self.source_owner,
            Some(
                self.source
                    .authored_expression_exposure(source_expression)
                    .unwrap_or(
                        crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation,
                    ),
            ),
            program.child_type_reference(application),
            None,
        )
    }

    fn lower_membership_expression(
        &mut self,
        expression: resolved::expression::ExpressionHandle,
        membership: &resolved::expression::TableMembershipExpression,
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        let Some(program) = self.program else {
            return Err(Diagnostic::error(
                "cannot lower executable domain membership without a resolved program context",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid));
        };
        let value = self.lower_value(membership.value)?;
        if !membership.domain_symbol.is_valid()
            && let Some(lowered) = lower_case_membership_expression(
                program,
                self.source,
                self.target_trees,
                value,
                membership.domain,
                membership.case_type_symbol,
                membership.case_symbol,
            )
        {
            if !membership.domain_arguments.is_empty() {
                return Err(Diagnostic::error(
                    "a sum case membership test takes no domain index arguments",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainIndexArityMismatch)
                .with_source_span(self.source.source_span(expression)));
            }
            return Ok(lowered);
        }

        let arguments = program
            .child_type_references(membership.domain_arguments)
            .iter()
            .map(|argument| {
                lower_type_reference_into_trees_with_origins(
                    program,
                    self.generic_origins,
                    self.target_trees,
                    argument,
                    self.source.authored_expression_exposure(expression),
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let lowered = &self.lowered_expressions;
        let source = self.source;
        let carrier = crate::types::domain_cast_accounting::type_for_domain_selection(
            program,
            self.target_trees,
            self.source_owner,
            value,
            |typed, subject| {
                let reference = lowered
                    .last_source_for_lowered(subject)
                    .and_then(|original| {
                        super::member_binding::declared_type(program, source, original, 0)
                    });
                reference
                    .map(|ty| {
                        lower_type_reference_into_trees_with_exposure(program, typed, ty, None)
                    })
                    .transpose()
            },
        )?;
        if membership.domain_symbol.is_valid() {
            return self
                .domain_test(
                    program,
                    value,
                    membership.domain_symbol,
                    carrier,
                    &arguments,
                )
                .map_err(|error| error.with_source_span(self.source.source_span(expression)));
        }
        let domain_name = display_name_path(self.source.name_path_members(membership.domain), "::");
        use crate::declaration_selection::{
            AuthoredDeclarationSelectionKind as Kind,
            AuthoredDeclarationSelectionLateBinding as Binding,
        };
        let (occurrence, at) = self
            .source
            .authored_selection_occurrences(expression)
            .find_map(|id| {
                let use_site = program.authored_declaration_selections().get(id)?;
                (use_site.kind() == Kind::DomainMembership).then_some((id, use_site.source_span()))
            })
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "unknown domain `{domain_name}` in executable membership expression",
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainCarrierIncompatible)
                .with_source_span(self.source.source_span(expression))
            })?;
        let written = crate::types::type_reference::carrier_qualifications::DomainUse {
            name: &domain_name,
            arguments: &arguments,
            reference: Some(at),
            retained: membership.domain_symbol,
        };
        let choices = carrier.map_or_else(Vec::new, |carrier| {
            written.on_operand(program, self.target_trees, carrier)
        });
        let symbol = match choices.as_slice() {
            [domain] => domain.symbol,
            [first, second, ..] => return Err(Diagnostic::error(format!(
                "ambiguous domain `{domain_name}`: both `{}` and `{}` apply to this type",
                program.symbols.display_path(first.symbol, "::"),
                program.symbols.display_path(second.symbol, "::"),
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::DomainAmbiguous)
            .with_source_span(at)),
            [] => return Err(Diagnostic::error(format!(
                "no visible domain `{domain_name}` qualifies the operand of this executable membership test",
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::DomainCarrierIncompatible)
            .with_source_span(at)),
        };
        self.target_trees
            .finalize_late_bound_authored_declaration_selection(
                occurrence,
                Binding::CheckedDomainMembership,
                symbol,
            )
            .map_err(|error| {
                Diagnostic::error(format!(
                    "internal compiler error: failed to record selected executable domain: {error:?}",
                ))
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid)
                .with_source_span(at)
            })?;
        self.domain_test(program, value, symbol, carrier, &arguments)
    }
    fn domain_test(
        &mut self,
        program: &resolved::SymbolResolvedTrees,
        value: typed::expression::ExpressionHandle,
        domain: symbols::SymbolHandle,
        carrier: Option<typed::types::TypeReferenceHandle>,
        arguments: &[typed::types::TypeReferenceHandle],
    ) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
        use typed::expression::{
            ExpressionNode, TableMatchArm, TableMatchExpression, TableSavedSubject,
        };
        if self.pending_blocks.is_none()
            || matches!(
                self.target().expression(value),
                ExpressionNode::SavedSubject(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::String(_)
            )
        {
            return lower_domain_membership_expression(
                program,
                self.target_trees,
                value,
                domain,
                carrier,
                arguments,
            );
        }
        // Expanding a domain predicate can read its subject zero or many times.
        // A computed executable operand must complete once before those reads.
        let source_span = self.target().source_span(value);
        let capture = self.target().insert_match_subject(value);
        let saved = self
            .target()
            .insert(ExpressionNode::SavedSubject(TableSavedSubject {
                component: Default::default(),
                capture,
                pattern_head: Default::default(),
            }));
        self.target().set_source_span(saved, source_span);
        let predicate = lower_domain_membership_expression(
            program,
            self.target_trees,
            saved,
            domain,
            carrier,
            arguments,
        )?;
        let subjects = self.target().insert_match_captures([capture]);
        let arms = self.target().insert_match_arms([TableMatchArm {
            patterns: Default::default(),
            guard: Default::default(),
            value: predicate,
            source_span,
        }]);
        Ok(self
            .target()
            .insert(ExpressionNode::Match(TableMatchExpression {
                subjects,
                arms,
            })))
    }
}

fn quotient_zero_value_target(
    program: &resolved::SymbolResolvedTrees,
    type_reference: &TypeReference,
) -> Option<String> {
    resolved_data_definition_for_type(program, type_reference)
        .filter(|definition| definition.quotient.is_some())
        .map(|definition| definition.name.as_str().to_owned())
}

pub(crate) fn resolved_data_definition_for_type<'program>(
    program: &'program resolved::SymbolResolvedTrees,
    type_reference: &'program TypeReference,
) -> Option<&'program resolved::data::DataDefinition> {
    if let TypeReference::Generic(application) = type_reference
        && program.symbols.sealed_intrinsic(application.base_symbol)
            == Some(language_core::sealed_intrinsics::SealedIntrinsic::LayoutStorageData)
        && let [semantic, _policy] = program.child_type_references(application.arguments)
    {
        return resolved_data_definition_for_type(program, semantic);
    }
    let (symbol, name) = match type_reference {
        TypeReference::Named { symbol, name, .. } => (*symbol, Some(name)),
        TypeReference::Generic(reference) => (reference.base_symbol, Some(&reference.base_name)),
        TypeReference::Constrained(reference) => {
            return resolved_data_definition_for_type(
                program,
                program.child_type_reference(reference.base_type),
            );
        }
        TypeReference::AliasUse { expansion, .. } => {
            return resolved_data_definition_for_type(program, expansion);
        }
        _ => return None,
    };
    if symbol.is_valid() {
        program.data_definition_by_symbol(symbol)
    } else {
        let name = name?;
        program
            .data_definitions
            .iter()
            .find(|definition| definition.name == *name)
    }
}

fn lower_unary_operator(
    operator: resolved::expression::UnaryOperator,
) -> typed::expression::UnaryOperator {
    match operator {
        resolved::expression::UnaryOperator::BitwiseNot => {
            typed::expression::UnaryOperator::BitwiseNot
        }
        resolved::expression::UnaryOperator::Dereference => {
            typed::expression::UnaryOperator::Dereference
        }
        resolved::expression::UnaryOperator::LogicalNot => {
            typed::expression::UnaryOperator::LogicalNot
        }
    }
}

#[cfg(test)]
mod lowered_expression_index_tests {
    use super::{LoweredExpressionIndex, resolved, typed};

    fn resolved_handle(
        arena_index: u32,
        generation: u32,
    ) -> resolved::expression::ExpressionHandle {
        resolved::expression::ExpressionHandle::from_parts(arena_index, generation)
    }

    fn typed_handle(arena_index: u32, generation: u32) -> typed::expression::ExpressionHandle {
        typed::expression::ExpressionHandle::from_parts(arena_index, generation)
    }

    #[test]
    fn inline_and_indexed_spill_preserve_keep_first_source_and_last_wins_lowered() {
        let mut index = LoweredExpressionIndex::new();
        let src_zero = resolved_handle(1, 1);
        let src_one = resolved_handle(2, 1);
        let low_zero = typed_handle(100, 1);
        let low_dup = typed_handle(101, 1);

        // Keep-first for `(source, fact_position)` and last-wins for `lowered`.
        index.insert(src_zero, false, low_zero);
        index.insert(src_zero, false, low_dup);
        index.insert(src_zero, true, low_dup);
        index.insert(src_one, false, low_zero);

        assert_eq!(index.get(src_zero, false), Some(low_zero));
        assert_eq!(index.get(src_zero, true), Some(low_dup));
        assert_eq!(index.last_source_for_lowered(low_zero), Some(src_one));
        assert_eq!(index.last_source_for_lowered(low_dup), Some(src_zero));

        // Spill past inline limit (16) and trigger rehash past initial 64-bucket table.
        for offset in 0..80u32 {
            let source = resolved_handle(10 + offset, 1);
            let lowered = typed_handle(200 + offset, 1);
            index.insert(source, offset % 2 == 0, lowered);
        }
        // Re-verify pre-spill semantics survived spillover and rehash identically.
        assert_eq!(index.get(src_zero, false), Some(low_zero));
        assert_eq!(index.get(src_zero, true), Some(low_dup));
        assert_eq!(index.last_source_for_lowered(low_zero), Some(src_one));
        assert_eq!(index.last_source_for_lowered(low_dup), Some(src_zero));

        // Post-spill duplicate source keeps first; shared lowered updates to latest source.
        let late_source = resolved_handle(500, 2);
        index.insert(resolved_handle(10, 1), true, typed_handle(999, 1));
        index.insert(late_source, false, typed_handle(200, 1));
        assert_eq!(
            index.get(resolved_handle(10, 1), true),
            Some(typed_handle(200, 1))
        );
        assert_eq!(
            index.last_source_for_lowered(typed_handle(200, 1)),
            Some(late_source)
        );
        assert_eq!(
            index.last_source_for_lowered(typed_handle(999, 1)),
            Some(resolved_handle(10, 1))
        );
        assert!(!index.contains(resolved_handle(500, 1), false));
    }
}
