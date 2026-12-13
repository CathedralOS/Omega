use crate::declaration_selection::AuthoredDeclarationSelectionExposure as SelectionExposure;
use crate::declaration_selection::product_operands::*;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::{
    SymbolResolvedTrees, expression as source_expression, types as source_types,
};
use crate::tables::{resolved_expressions, type_constraints};
use arena::{Handle, HandleSpan};
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

pub(crate) struct Captured {
    pub graph: ProductStaticOperandGraph,
    pub inputs: Vec<crate::source_state::expression::BuildSelectionInput>,
}

pub(crate) enum Operand {
    Designated(u32),
    ReflectedMember,
}

pub(crate) fn capture(
    source: &SymbolResolvedTrees,
    typed: &mut crate::source_state::TypedTrees,
    exposure: Option<SelectionExposure>,
    occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
    argument: &source_expression::StaticMachineArgument,
    role: Operand,
) -> Result<Captured, Diagnostic> {
    // A designated operand's root already has its own selection record. The
    // argument of a reflection machine is an ordinary expression whose root
    // belongs to that expression's ledger together with its nested inputs.
    let (argument_ordinal, descriptor) = match role {
        Operand::Designated(ordinal) => (ordinal, true),
        Operand::ReflectedMember => (0, false),
    };
    let mut capture = Capture {
        source,
        typed,
        exposure,
        graph: ProductStaticOperandGraph::default(),
        inputs: Vec::new(),
        argument_ordinal,
        expressions: SmallHandleMap::default(),
        captures: SmallHandleMap::default(),
        active: SmallActiveHandleStack::default(),
    };
    capture.graph.root = capture.operand(argument, occurrences, descriptor)?;
    Ok(Captured {
        graph: capture.graph,
        inputs: capture.inputs,
    })
}

const CAPTURE_INLINE_THRESHOLD: usize = 16;

fn hash_key<K: std::hash::Hash>(key: &K) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(key) as usize
}

struct SmallHandleMap<K, V> {
    entries: Vec<(K, V)>,
    slots: Vec<Option<usize>>,
}

impl<K, V> Default for SmallHandleMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<K: Copy + Eq + std::hash::Hash, V: Copy> SmallHandleMap<K, V> {
    fn place_slot(slots: &mut [Option<usize>], key: K, entry_index: usize) {
        let mask = slots.len() - 1;
        let mut slot_position = hash_key(&key) & mask;
        while slots[slot_position].is_some() {
            slot_position = (slot_position + 1) & mask;
        }
        slots[slot_position] = Some(entry_index);
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity];
        for (entry_index, &(key, _)) in self.entries.iter().enumerate() {
            Self::place_slot(&mut slots, key, entry_index);
        }
        self.slots = slots;
    }

    fn get(&self, key: K) -> Option<V> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .find(|(existing, _)| *existing == key)
                .map(|(_, value)| *value);
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = hash_key(&key) & mask;
        while let Some(entry_index) = self.slots[slot_position] {
            let (existing, value) = self.entries[entry_index];
            if existing == key {
                return Some(value);
            }
            slot_position = (slot_position + 1) & mask;
        }
        None
    }

    fn insert(&mut self, key: K, value: V) {
        let entry_index = self.entries.len();
        self.entries.push((key, value));
        let entry_count = self.entries.len();
        if entry_count <= CAPTURE_INLINE_THRESHOLD {
            return;
        }
        if self.slots.is_empty() {
            let capacity = entry_count
                .saturating_mul(2)
                .max(CAPTURE_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild_slots(capacity);
        } else if entry_count.saturating_mul(4) >= self.slots.len().saturating_mul(3) {
            let capacity = self.slots.len().saturating_mul(2);
            self.rebuild_slots(capacity);
        } else {
            Self::place_slot(&mut self.slots, key, entry_index);
        }
    }
}

struct SmallActiveHandleStack<K> {
    stack: Vec<K>,
    slots: Vec<Option<K>>,
}

impl<K> Default for SmallActiveHandleStack<K> {
    fn default() -> Self {
        Self {
            stack: Vec::new(),
            slots: Vec::new(),
        }
    }
}

impl<K: Copy + Eq + std::hash::Hash> SmallActiveHandleStack<K> {
    fn place_slot(slots: &mut [Option<K>], key: K) {
        let mask = slots.len() - 1;
        let mut slot_position = hash_key(&key) & mask;
        while slots[slot_position].is_some() {
            slot_position = (slot_position + 1) & mask;
        }
        slots[slot_position] = Some(key);
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity];
        for &key in &self.stack {
            Self::place_slot(&mut slots, key);
        }
        self.slots = slots;
    }

    fn contains(&self, key: K) -> bool {
        if self.slots.is_empty() {
            return self.stack.contains(&key);
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = hash_key(&key) & mask;
        while let Some(existing) = self.slots[slot_position] {
            if existing == key {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
        false
    }

    fn push(&mut self, key: K) {
        self.stack.push(key);
        let active_count = self.stack.len();
        if active_count <= CAPTURE_INLINE_THRESHOLD {
            return;
        }
        if self.slots.is_empty() {
            let capacity = active_count
                .saturating_mul(2)
                .max(CAPTURE_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild_slots(capacity);
        } else if active_count.saturating_mul(4) >= self.slots.len().saturating_mul(3) {
            let capacity = self.slots.len().saturating_mul(2);
            self.rebuild_slots(capacity);
        } else {
            Self::place_slot(&mut self.slots, key);
        }
    }

    fn pop(&mut self) {
        let Some(removed) = self.stack.pop() else {
            return;
        };
        if self.slots.is_empty() {
            return;
        }
        let mask = self.slots.len() - 1;
        let mut slot_position = hash_key(&removed) & mask;
        while let Some(existing) = self.slots[slot_position] {
            if existing == removed {
                break;
            }
            slot_position = (slot_position + 1) & mask;
        }
        if self.slots[slot_position].is_none() {
            return;
        }
        let mut empty_position = slot_position;
        let mut probe_position = (slot_position + 1) & mask;
        while let Some(candidate) = self.slots[probe_position] {
            let home_position = hash_key(&candidate) & mask;
            let dist_from_home = probe_position.wrapping_sub(home_position) & mask;
            let dist_to_empty = probe_position.wrapping_sub(empty_position) & mask;
            if dist_from_home >= dist_to_empty {
                self.slots[empty_position] = Some(candidate);
                empty_position = probe_position;
            }
            probe_position = (probe_position + 1) & mask;
        }
        self.slots[empty_position] = None;
    }
}

struct Capture<'a> {
    source: &'a SymbolResolvedTrees,
    typed: &'a mut crate::source_state::TypedTrees,
    exposure: Option<SelectionExposure>,
    graph: ProductStaticOperandGraph,
    inputs: Vec<crate::source_state::expression::BuildSelectionInput>,
    argument_ordinal: u32,
    expressions:
        SmallHandleMap<source_expression::ExpressionHandle, Handle<ProductOperandExpression>>,
    captures:
        SmallHandleMap<Handle<source_expression::MatchSubjectCapture>, Handle<ProductMatchSubject>>,
    active: SmallActiveHandleStack<source_expression::ExpressionHandle>,
}
impl Capture<'_> {
    fn retain_coordinate(
        &mut self,
        occurrence: crate::source_selections::AuthoredDeclarationSelectionOccurrenceId,
        from_type_producer: bool,
    ) -> Result<Handle<ProductOperandSelection>, Diagnostic> {
        let ledger = if from_type_producer {
            self.typed.authored_declaration_selections()
        } else {
            self.source.authored_declaration_selections()
        };
        let selection = ledger.get(occurrence).ok_or_else(|| {
            Diagnostic::error("original static input retains an unknown selection")
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
        })?;
        let retained = self
            .typed
            .authored_declaration_selections()
            .get(occurrence)
            .ok_or_else(|| {
                Diagnostic::error("captured static operand lost its typed selection occurrence")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
            })?;
        self.inputs
            .push(crate::source_state::expression::BuildSelectionInput {
                occurrence,
                argument_ordinal: self.argument_ordinal,
                resolved_target: retained
                    .target()
                    .as_resolved()
                    .map(|target| target.selected_symbol()),
                target: retained.target(),
            });
        Ok(self.graph.selections.insert(ProductOperandSelection {
            source_span: selection.source_span(),
            exposure: selection.exposure(),
            kind: Some(selection.kind()),
        }))
    }
    fn type_name(
        &mut self,
        name: &DiagnosticName,
        symbol: SymbolHandle,
        kind: crate::declaration_selection::AuthoredDeclarationSelectionKind,
    ) -> Result<Handle<ProductOperandName>, Diagnostic> {
        let occurrence = crate::types::type_reference::retain_type_reference_recipe_selection(
            self.source,
            self.typed,
            name,
            symbol,
            self.exposure,
            kind,
        )?;
        let mut retained = self.named(name, symbol);
        if let Some(occurrence) = occurrence {
            retained.authored_selection = self.retain_coordinate(occurrence, true)?;
        }
        Ok(self.graph.names.insert(retained))
    }
    fn operand_selection(
        &mut self,
        argument: &source_expression::StaticMachineArgument,
        occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
    ) -> Result<Handle<ProductOperandSelection>, Diagnostic> {
        use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
        if argument.path.is_empty() || !argument.path.iter().any(|name| name.is_source_backed()) {
            return Ok(Handle::invalid());
        }
        if argument.symbol.is_valid()
            && matches!(
                self.source.symbols.get(argument.symbol).kind,
                symbols::SymbolKind::Local
                    | symbols::SymbolKind::Parameter
                    | symbols::SymbolKind::TypeParameter
                    | symbols::SymbolKind::ConformanceParameter
                    | symbols::SymbolKind::MachineParameter
                    | symbols::SymbolKind::PropositionParameter
                    | symbols::SymbolKind::PropositionMachineParameter
            )
        {
            return Ok(Handle::invalid());
        }
        if !argument.symbol.is_valid()
            && argument.application.is_none()
            && argument.evidence_projection.is_none()
            && let [name] = argument.path.as_ref()
            && application_identity::const_value::boolean_literal_spelling(name.as_str()).is_some()
        {
            return Ok(Handle::invalid());
        }
        let occurrence = argument.authored_selection.ok_or_else(|| {
            Diagnostic::error("original static input has no exact argument selection attachment")
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
        })?;
        if !occurrences.contains(&occurrence) {
            return Err(Diagnostic::error(
                "static input attachment belongs to another original call",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid));
        }
        let selection = self
            .source
            .authored_declaration_selections()
            .get(occurrence)
            .ok_or_else(|| {
                Diagnostic::error("static input attachment has no current ledger row")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
            })?;
        if !matches!(selection.kind(), Kind::StaticArgument | Kind::Conformance) {
            return Err(
                Diagnostic::error("static input attachment has another selection kind")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid),
            );
        }
        let selection = self.retain_coordinate(occurrence, false)?;
        self.inputs
            .last_mut()
            .expect("retained static input row")
            .resolved_target = argument.authored_selection_target;
        Ok(selection)
    }
    fn declaration(&self, symbol: SymbolHandle) -> Option<source_text::SourceSpan> {
        symbol
            .is_valid()
            .then(|| self.source.symbols.symbol_provenance_source_span(symbol))
            .flatten()
    }
    fn named(&self, name: &DiagnosticName, symbol: SymbolHandle) -> ProductOperandName {
        ProductOperandName {
            authored_selection: Handle::invalid(),
            text: name.as_str().to_owned(),
            source_span: name.source_span(),
            declaration: self.declaration(symbol),
            builtin_type: symbol
                .is_valid()
                .then(|| self.source.symbols.builtin_type_atom(symbol))
                .flatten(),
            builtin_function: symbol
                .is_valid()
                .then(|| self.source.symbols.builtin_function_for_symbol(symbol))
                .flatten(),
        }
    }
    fn name(&mut self, name: &DiagnosticName, symbol: SymbolHandle) -> Handle<ProductOperandName> {
        let value = self.named(name, symbol);
        self.graph.names.insert(value)
    }
    fn names(
        &mut self,
        names: &[DiagnosticName],
        last_symbol: SymbolHandle,
    ) -> HandleSpan<ProductOperandName> {
        let names = names
            .iter()
            .enumerate()
            .map(|(index, name)| {
                self.named(
                    name,
                    if index + 1 == names.len() {
                        last_symbol
                    } else {
                        SymbolHandle::invalid()
                    },
                )
            })
            .collect::<Vec<_>>();
        self.graph.names.insert_many(names)
    }
    fn operand(
        &mut self,
        argument: &source_expression::StaticMachineArgument,
        occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
        descriptor: bool,
    ) -> Result<Handle<ProductStaticOperand>, Diagnostic> {
        let path = self.names(&argument.path, argument.symbol);
        let structural_type = if argument.type_reference.is_valid() {
            self.ty_handle(argument.type_reference)?
        } else {
            Handle::invalid()
        };
        let application = if let Some(application) = &argument.application {
            let source = self.source;
            let lifetimes = self.names(&application.lifetime_arguments, SymbolHandle::invalid());
            let arguments = application
                .arguments
                .iter()
                .map(|argument| self.operand(argument, occurrences, false))
                .collect::<Result<Vec<_>, _>>()?;
            let arguments = self.graph.static_arguments.insert_many(arguments);
            let member = if application.member.is_valid() {
                let member = resolved_expressions(source)
                    .static_member(application.member)
                    .ok_or_else(|| {
                        Diagnostic::error("designated operand has a foreign member handle")
                            .with_refusal_kind(
                                diagnostics::TypingRefusalKind::BuildSelectionInvalid,
                            )
                    })?;
                self.operand(member, occurrences, false)?
            } else {
                Handle::invalid()
            };
            self.graph.applications.insert(ProductStaticApplication {
                lifetimes,
                arguments,
                member,
            })
        } else {
            Handle::invalid()
        };
        let projection = argument.evidence_projection.as_ref().map(|projection| {
            (
                self.name(&projection.term, SymbolHandle::invalid()),
                self.name(&projection.member, SymbolHandle::invalid()),
            )
        });
        let authored_selection = if descriptor {
            Handle::invalid()
        } else {
            self.operand_selection(argument, occurrences)?
        };
        Ok(self.graph.operands.insert(ProductStaticOperand {
            authored_selection,
            path,
            application,
            structural_type,
            integer: argument.const_literal.clone(),
            projection,
            declaration: self.declaration(argument.symbol),
        }))
    }
    fn ty_handle(
        &mut self,
        handle: Handle<source_types::TypeReference>,
    ) -> Result<Handle<ProductOperandType>, Diagnostic> {
        let source = self.source;
        self.ty(source.child_type_reference(handle))
    }
    fn types(
        &mut self,
        span: HandleSpan<source_types::TypeReference>,
    ) -> Result<HandleSpan<Handle<ProductOperandType>>, Diagnostic> {
        let source = self.source;
        let values = source
            .child_type_references(span)
            .iter()
            .map(|reference| self.ty(reference))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(self.graph.type_arguments.insert_many(values))
    }
    fn ty(
        &mut self,
        reference: &source_types::TypeReference,
    ) -> Result<Handle<ProductOperandType>, Diagnostic> {
        use source_types::TypeReference as Source;
        let source = self.source;
        let value = match reference {
        Source::Unit => ProductOperandType::Unit,
        Source::Named { name, symbol, .. } => {
            ProductOperandType::Named(self.type_name(name, *symbol, crate::declaration_selection::AuthoredDeclarationSelectionKind::TypeReference)?)
        }
        Source::Generic(value) => ProductOperandType::Generic {
            name: self.type_name(&value.base_name, value.base_symbol, crate::declaration_selection::AuthoredDeclarationSelectionKind::TypeReference)?,
            lifetimes: self.names(&value.lifetime_arguments, SymbolHandle::invalid()),
            arguments: self.types(value.arguments)?,
        },
        Source::Reference(value) => ProductOperandType::Reference {
            referee: self.ty_handle(value.referee)?,
            access: value.access,
            lifetime: value
                .lifetime
                .as_ref()
                .map(|name| self.name(name, SymbolHandle::invalid())),
        },
        Source::Slice(value) => ProductOperandType::Slice(self.ty_handle(value.element_type)?),
        Source::FixedArray(value) => ProductOperandType::Array {
            element: self.ty_handle(value.element_type)?,
            length: match &value.length {
                source_types::FixedArrayLength::Literal(value) => {
                    ProductArrayLength::Literal(*value)
                }
                source_types::FixedArrayLength::Expression(value) => {
                    ProductArrayLength::Expression(self.ty_handle(*value)?)
                }
                source_types::FixedArrayLength::ConstParameter { symbol, name } => {
                    ProductArrayLength::Parameter(self.type_name(name, *symbol, crate::declaration_selection::AuthoredDeclarationSelectionKind::StaticPathSegment)?)
                }
                source_types::FixedArrayLength::ConstCall { machine, name } => {
                    ProductArrayLength::Call(self.type_name(name, *machine, crate::declaration_selection::AuthoredDeclarationSelectionKind::StaticPathSegment)?)
                }
            },
        },
        Source::Constrained(value) => {
            let base = self.ty_handle(value.base_type)?;
            let constraints = type_constraints(source).span_or_empty(value.constraints).iter().map(|constraint| self.constraint(constraint)).collect::<Result<Vec<_>, _>>()?;
            ProductOperandType::Constrained {
                base,
                constraints: self.graph.constraints.insert_many(constraints),
            }
        }
        Source::ConstExpression(value) => {
            ProductOperandType::ConstExpression(self.expression(value.expression)?)
        }
        Source::Callable { .. } => {
            return Err(Diagnostic::error(
                "captured Product static type cannot yet retain a complete scoped callable contract",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid));
        }
        Source::AliasUse {
            application,
            provenance,
            ..
        } => {
            let (declaration, name) = match application.as_ref() {
                Source::Named { symbol, name, .. } => (*symbol, name),
                Source::Generic(generic) => (generic.base_symbol, &generic.base_name),
                _ => {
                    return Err(Diagnostic::error(
                        "captured Product alias lost its written type application",
                    )
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypeAliasApplicationInvalid));
                }
            };
            crate::types::type_reference::alias_uses::check_declaration(
                source,
                declaration,
                provenance.declaration_source,
                name.source_span(),
            )?;
            // Product formation checks the written arguments and substitutes the
            // selected alias's own expansion in its declaring scope.
            return self.ty(application);
        }
    };
        Ok(self.graph.types.insert(value))
    }
    fn constraint(
        &mut self,
        value: &source_types::TypeConstraint,
    ) -> Result<ProductOperandConstraint, Diagnostic> {
        Ok(match value {
            source_types::TypeConstraint::Named(name) => {
                ProductOperandConstraint::Named(self.name(name, SymbolHandle::invalid()))
            }
            source_types::TypeConstraint::ArithmeticDomain(policy) => {
                ProductOperandConstraint::Arithmetic(*policy)
            }
            source_types::TypeConstraint::Domain(value) => ProductOperandConstraint::Domain {
                name: self.type_name(
                    &value.name,
                    SymbolHandle::invalid(),
                    crate::declaration_selection::AuthoredDeclarationSelectionKind::DomainMembership,
                )?,
                arguments: self.types(value.arguments)?,
            },
        })
    }
    fn expression_span(
        &mut self,
        span: HandleSpan<source_expression::ExpressionHandle>,
    ) -> Result<HandleSpan<Handle<ProductOperandExpression>>, Diagnostic> {
        let source = self.source;
        let values = resolved_expressions(source)
            .expression_handles(span)
            .iter()
            .map(|value| self.expression(*value))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(self.graph.expression_arguments.insert_many(values))
    }
    fn capture_subject(
        &mut self,
        capture: Handle<source_expression::MatchSubjectCapture>,
    ) -> Result<Handle<ProductMatchSubject>, Diagnostic> {
        if let Some(value) = self.captures.get(capture) {
            return Ok(value);
        }
        let subject = resolved_expressions(self.source)
            .match_subject(capture)
            .subject;
        let subject = self.expression(subject)?;
        let value = self
            .graph
            .match_subjects
            .insert(ProductMatchSubject { subject });
        self.captures.insert(capture, value);
        Ok(value)
    }
    fn expression_selections(
        &mut self,
        expression: source_expression::ExpressionHandle,
    ) -> Result<HandleSpan<ProductOperandSelection>, Diagnostic> {
        let source = self.source;
        let ledger = source.authored_declaration_selections();
        let mut selections = Vec::new();
        for occurrence in resolved_expressions(source).authored_selection_occurrences(expression) {
            let selection = ledger.get(occurrence).ok_or_else(|| {
                Diagnostic::error(
                    "internal compiler error: source expression references an unknown selection",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(source.tables.bodies.expressions.source_span(expression))
            })?;
            let retained = self
                .typed
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| {
                    Diagnostic::error("captured expression lost its typed selection occurrence")
                        .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                })?;
            self.inputs
                .push(crate::source_state::expression::BuildSelectionInput {
                    occurrence,
                    argument_ordinal: self.argument_ordinal,
                    resolved_target: retained
                        .target()
                        .as_resolved()
                        .map(|target| target.selected_symbol()),
                    target: retained.target(),
                });
            selections.push(ProductOperandSelection {
                source_span: selection.source_span(),
                exposure: selection.exposure(),
                kind: Some(selection.kind()),
            });
        }
        Ok(self.graph.selections.insert_many(selections))
    }

    fn expression(
        &mut self,
        expression: source_expression::ExpressionHandle,
    ) -> Result<Handle<ProductOperandExpression>, Diagnostic> {
        if !expression.is_valid() {
            return Ok(Handle::invalid());
        }
        if let Some(value) = self.expressions.get(expression) {
            return Ok(value);
        }
        let source = self.source;
        let span = source.tables.bodies.expressions.source_span(expression);
        if self.active.contains(expression) {
            return Err(Diagnostic::error(
                "designated static operand has a cyclic source expression",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
            .with_source_span(span));
        }
        self.active.push(expression);
        use source_expression::ExpressionNode as Source;
        let kind = match source.tables.bodies.expressions.expression(expression) {
            Source::Integer(value) => ProductExpressionKind::Integer(value.clone()),
            Source::Float(value) => ProductExpressionKind::Float(value.clone()),
            Source::UndeterminedNaN(value) => ProductExpressionKind::UndeterminedNaN(*value),
            Source::Boolean(value) => ProductExpressionKind::Boolean(*value),
            Source::String(value) => ProductExpressionKind::Text(value.to_vec()),
            Source::Name(value) => ProductExpressionKind::Name(self.names(
                resolved_expressions(source).name_path_members(value.members),
                value.symbol,
            )),
            Source::ArrayLiteral(values) => {
                ProductExpressionKind::Array(self.expression_span(*values)?)
            }
            Source::Binary(value) => ProductExpressionKind::Binary {
                left: self.expression(value.left)?,
                operator: binary(value.operator),
                right: self.expression(value.right)?,
            },
            Source::Unary(value) => ProductExpressionKind::Unary {
                operand: self.expression(value.operand)?,
                operator: match value.operator {
                    source_expression::UnaryOperator::BitwiseNot => {
                        ProductUnaryOperator::BitwiseNot
                    }
                    source_expression::UnaryOperator::Dereference => {
                        ProductUnaryOperator::Dereference
                    }
                    source_expression::UnaryOperator::LogicalNot => {
                        ProductUnaryOperator::LogicalNot
                    }
                },
            },
            Source::Member(value) => ProductExpressionKind::Member {
                receiver: self.expression(value.receiver)?,
                member: self.name(&value.member, value.member_symbol),
            },
            Source::Indexed(value) => ProductExpressionKind::Indexed {
                receiver: self.expression(value.collection)?,
                index: self.expression(value.index)?,
            },
            Source::Borrow(value) => ProductExpressionKind::Borrow {
                target: self.expression(value.target)?,
                access: value.access,
            },
            Source::Atomic(value) => ProductExpressionKind::Atomic {
                value: self.expression(value.value)?,
                result: self.expression(value.result)?,
                ordering: value.ordering,
                result_custody: value.result_custody,
            },
            Source::Range(value) => ProductExpressionKind::Range {
                start: self.expression(value.start)?,
                end: self.expression(value.end)?,
                inclusive: value.end_inclusive,
            },
            Source::Membership(value) => ProductExpressionKind::Membership {
                value: self.expression(value.value)?,
                domain: self.names(
                    resolved_expressions(source).name_path_members(value.domain),
                    value.domain_symbol,
                ),
                declaration: self.declaration(value.domain_symbol),
                case_type: self.declaration(value.case_type_symbol),
                case: self.declaration(value.case_symbol),
            },
            Source::RequirementBinding(binding) => return self.expression(binding.machine),
            Source::ZeroValue(value) => ProductExpressionKind::ZeroValue(self.ty_handle(*value)?),
            Source::TypeExpression(value) => {
                ProductExpressionKind::TypeExpression(self.ty_handle(*value)?)
            }
            Source::Call(value) => {
                let receiver = self.expression(value.receiver)?;
                let target = self.name(&value.target, value.target_symbol);
                let owner = if value.requirement_application.is_valid() {
                    self.ty_handle(value.requirement_application)?
                } else {
                    Handle::invalid()
                };
                let static_arguments = value
                    .machine_arguments
                    .iter()
                    .map(|value| {
                        self.operand(
                            value,
                            &resolved_expressions(source)
                                .authored_selection_occurrences(expression)
                                .collect::<Vec<_>>(),
                            false,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let static_arguments = self.graph.static_arguments.insert_many(static_arguments);
                let arguments = self.expression_span(value.arguments)?;
                let evidence = self.names(&value.evidence_arguments, SymbolHandle::invalid());
                ProductExpressionKind::Call {
                    receiver,
                    target,
                    owner,
                    static_arguments,
                    arguments,
                    evidence,
                    acknowledgement: value.operational_acknowledgement,
                }
            }
            Source::Cast(value) => ProductExpressionKind::Cast {
                value: self.expression(value.value)?,
                target: self.ty_handle(value.target_type)?,
                policy: value.domain,
                domain: self.names(
                    resolved_expressions(source).name_path_members(value.semantic_domain),
                    value.semantic_domain_symbol,
                ),
                domain_arguments: self.types(value.semantic_domain_arguments)?,
                form: value.form,
            },
            Source::StructLiteral(value) => {
                let name = self.name(&value.type_name, value.type_symbol);
                let case = value
                    .case_name
                    .as_ref()
                    .map(|name| self.name(name, value.case_symbol.unwrap_or_default()));
                let fields = resolved_expressions(source)
                    .struct_fields(value.fields)
                    .iter()
                    .map(|field| {
                        Ok(ProductOperandField {
                            name: self.name(&field.name, field.field_symbol),
                            value: self.expression(field.value)?,
                        })
                    })
                    .collect::<Result<Vec<_>, Diagnostic>>()?;
                ProductExpressionKind::Record {
                    zero_omitted_fields: value.zero_omitted_fields,
                    name,
                    case,
                    fields: self.graph.fields.insert_many(fields),
                }
            }
            Source::SavedSubject(value) => ProductExpressionKind::SavedSubject {
                component: value.component,
                capture: self.capture_subject(value.capture)?,
                pattern_head: self.expression(value.pattern_head)?,
            },
            Source::Block(_) => {
                return Err(Diagnostic::error(
                    "a block value cannot be a designated static operand",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::BlockValuePositionInvalid)
                .with_source_span(span));
            }
            Source::Match(value) => {
                let table = resolved_expressions(source);
                if table.match_captures(*value).is_empty() {
                    return Err(Diagnostic::error(
                        "a match without a subject cannot be a designated static operand",
                    )
                    .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                    .with_source_span(span));
                }
                let captures = table
                    .match_captures(*value)
                    .iter()
                    .map(|&capture| self.capture_subject(capture))
                    .collect::<Result<Vec<_>, _>>()?;
                let subjects = self.graph.match_captures.insert_many(captures);
                let arms = resolved_expressions(source)
                    .match_arms(value.arms)
                    .iter()
                    .map(|arm| {
                        let patterns = table
                            .match_patterns(arm.patterns)
                            .iter()
                            .map(|&pattern| self.pattern(pattern))
                            .collect::<Result<Vec<_>, _>>()?;
                        Ok(ProductMatchArm {
                            patterns: self.graph.match_patterns.insert_many(patterns),
                            guard: self.expression(arm.guard)?,
                            value: self.expression(arm.value)?,
                            source_span: arm.source_span,
                        })
                    })
                    .collect::<Result<Vec<_>, Diagnostic>>()?;
                ProductExpressionKind::Match {
                    subjects,
                    arms: self.graph.match_arms.insert_many(arms),
                }
            }
        };
        let authored_selections = self.expression_selections(expression)?;
        let value = self.graph.expressions.insert(ProductOperandExpression {
            source_span: span,
            authored_selections,
            kind,
        });
        self.active.pop();
        self.expressions.insert(expression, value);
        Ok(value)
    }
    fn pattern(
        &mut self,
        pattern: source_expression::MatchPattern,
    ) -> Result<ProductMatchPattern, Diagnostic> {
        let source = self.source;
        Ok(match pattern {
            source_expression::MatchPattern::Wildcard => ProductMatchPattern::Wildcard,
            source_expression::MatchPattern::Value(value) => {
                ProductMatchPattern::Value(self.expression(value)?)
            }
            source_expression::MatchPattern::Destructure(value)
                if value.subject_binding.is_valid() =>
            {
                ProductMatchPattern::Wildcard
            }
            source_expression::MatchPattern::Destructure(value) => {
                let head = self.expression(value.head)?;
                let fields = resolved_expressions(source)
                    .match_fields(value.fields)
                    .iter()
                    .map(|field| {
                        Ok(ProductMatchField {
                            component: field.component,
                            member: self.name(&field.member, field.field_symbol),
                            action: match &field.action {
                                source_expression::MatchFieldAction::Bind(name) => {
                                    ProductMatchFieldAction::Bind(
                                        self.name(name, SymbolHandle::invalid()),
                                    )
                                }
                                source_expression::MatchFieldAction::Equal(value) => {
                                    ProductMatchFieldAction::Equal(self.expression(*value)?)
                                }
                                source_expression::MatchFieldAction::Waive => {
                                    ProductMatchFieldAction::Waive
                                }
                            },
                        })
                    })
                    .collect::<Result<Vec<_>, Diagnostic>>()?;
                let fields = self.graph.match_fields.insert_many(fields);
                let selectors = resolved_expressions(source)
                    .match_proof_selectors(value.proof_selectors)
                    .iter()
                    .map(|selector| ProductProofSelector {
                        output: self.name(&selector.output_field, SymbolHandle::invalid()),
                        binding: self.name(&selector.binding, SymbolHandle::invalid()),
                    })
                    .collect::<Vec<_>>();
                ProductMatchPattern::Destructure {
                    head,
                    fields,
                    has_rest: value.has_rest,
                    guard: self.expression(value.guard)?,
                    condition: self.expression(value.condition)?,
                    proof_selectors: self.graph.proof_selectors.insert_many(selectors),
                }
            }
        })
    }
}
fn binary(value: source_expression::BinaryOperator) -> ProductBinaryOperator {
    use source_expression::BinaryOperator as Source;
    match value {
        Source::Add => ProductBinaryOperator::Add,
        Source::And => ProductBinaryOperator::And,
        Source::BitwiseAnd => ProductBinaryOperator::BitwiseAnd,
        Source::BitwiseOr => ProductBinaryOperator::BitwiseOr,
        Source::BitwiseXor => ProductBinaryOperator::BitwiseXor,
        Source::Divide => ProductBinaryOperator::Divide,
        Source::Equal => ProductBinaryOperator::Equal,
        Source::Greater => ProductBinaryOperator::Greater,
        Source::GreaterOrEqual => ProductBinaryOperator::GreaterOrEqual,
        Source::Less => ProductBinaryOperator::Less,
        Source::LessOrEqual => ProductBinaryOperator::LessOrEqual,
        Source::Modulo => ProductBinaryOperator::Modulo,
        Source::Multiply => ProductBinaryOperator::Multiply,
        Source::NotEqual => ProductBinaryOperator::NotEqual,
        Source::Or => ProductBinaryOperator::Or,
        Source::ShiftLeft => ProductBinaryOperator::ShiftLeft,
        Source::ShiftRight => ProductBinaryOperator::ShiftRight,
        Source::Subtract => ProductBinaryOperator::Subtract,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_handle_map_and_active_stack_promote_and_remove_cleanly() {
        let mut map: SmallHandleMap<u32, u64> = SmallHandleMap::default();
        let mut stack: SmallActiveHandleStack<u32> = SmallActiveHandleStack::default();
        for key in 0..48u32 {
            assert_eq!(map.get(key), None);
            map.insert(key, u64::from(key) * 3);
            assert_eq!(map.get(key), Some(u64::from(key) * 3));
            assert!(!stack.contains(key));
            stack.push(key);
            assert!(stack.contains(key));
        }
        assert!(!map.slots.is_empty());
        assert!(!stack.slots.is_empty());
        for key in 0..48u32 {
            assert_eq!(map.get(key), Some(u64::from(key) * 3));
        }
        for key in (0..48u32).rev() {
            assert!(stack.contains(key));
            stack.pop();
            assert!(!stack.contains(key));
        }
        assert!(!stack.contains(99));
    }
}
