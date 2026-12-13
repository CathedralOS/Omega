//! A callable type owns its argument namespace and the contract it publishes.
//!
//! The surrounding declaration supplies lexical binders; it is separate from
//! the callable's own formals and from provenance retained while expanding an
//! alias. A machine selection never changes this declared contract.

use crate::source_resolved::signature::StateSignature;
use arena::Handle;
use symbols::SymbolHandle;

pub type RuntimeCallableContractHandle = Handle<RuntimeCallableContract>;

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub struct RuntimeCallableContract {
    pub signature: StateSignature,
    pub lexical_owner: SymbolHandle,
    pub definition_references: Vec<source_text::SourceSpan>,
}

/// A signature's dependencies retain the scope that binds each operand.
/// Consumers can inspect free inputs without mistaking the callable's own
/// arguments, nested binders or reserved result for outside dependencies.
#[derive(Default)]
pub struct ResolvedSignatureInputs<'program> {
    scopes: Vec<SignatureInputScope>,
    pub types: Vec<(
        usize,
        &'program crate::source_resolved::types::TypeReference,
    )>,
    pub expressions: Vec<(usize, crate::source_resolved::expression::ExpressionHandle)>,
    visited_expressions: VisitedExpressionSet,
    pub static_arguments: Vec<(
        usize,
        &'program crate::source_resolved::expression::StaticMachineArgument,
    )>,
    pub symbols: Vec<(usize, SymbolHandle)>,
    pub invocations: Vec<(
        usize,
        &'program crate::source_resolved::name::DiagnosticName,
    )>,
    unresolved: bool,
}

const SORTED_BOUND_THRESHOLD: usize = 8;
const INITIAL_VISITED_TABLE_SLOTS: usize = 8;

#[inline]
fn visited_key_slot_hash(scope: usize, arena_index: u32, generation: u32) -> u64 {
    let low = arena_index as u64;
    let gen_part = generation as u64;
    let mixed_a = (scope as u64) ^ (low << 17) ^ (low >> 7) ^ (gen_part << 29) ^ (gen_part >> 3);
    let mixed_b = mixed_a ^ (mixed_a >> 33);
    mixed_b ^ (mixed_b >> 16)
}

/// Open-addressed power-of-two linear-probing set for deduplicating visited
/// `(scope, arena_index, generation)` expression keys in O(1) amortized time
/// without heap allocation when no expressions are visited.
#[derive(Default)]
struct VisitedExpressionSet {
    slots: Vec<Option<(usize, u32, u32)>>,
    count: usize,
}

impl VisitedExpressionSet {
    fn insert(&mut self, key: (usize, u32, u32)) -> bool {
        if self.slots.is_empty() {
            self.rehash(INITIAL_VISITED_TABLE_SLOTS);
        } else if (self.count + 1) * 2 > self.slots.len() {
            self.rehash(self.slots.len() * 2);
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = (visited_key_slot_hash(key.0, key.1, key.2) as usize) & mask;
        loop {
            match self.slots[slot_index] {
                None => {
                    self.slots[slot_index] = Some(key);
                    self.count += 1;
                    return true;
                }
                Some(existing) if existing == key => return false,
                Some(_) => {
                    slot_index = (slot_index + 1) & mask;
                }
            }
        }
    }

    fn rehash(&mut self, new_slot_count: usize) {
        let mut next_slots = vec![None; new_slot_count];
        let mask = new_slot_count - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot_index = (visited_key_slot_hash(entry.0, entry.1, entry.2) as usize) & mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = Some(entry);
        }
        self.slots = next_slots;
    }
}

#[inline]
fn symbol_order_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

#[derive(Default)]
struct SignatureInputScope {
    parent: Option<usize>,
    declaration: SymbolHandle,
    bound: Vec<SymbolHandle>,
    sorted_bound: Vec<(u32, u32)>,
}

impl SignatureInputScope {
    fn from_bound(
        parent: Option<usize>,
        declaration: SymbolHandle,
        bound: Vec<SymbolHandle>,
    ) -> Self {
        let sorted_bound = if bound.len() > SORTED_BOUND_THRESHOLD {
            let mut keys = bound
                .iter()
                .map(|&symbol| symbol_order_key(symbol))
                .collect::<Vec<_>>();
            keys.sort_unstable();
            keys.dedup();
            keys
        } else {
            Vec::new()
        };
        Self {
            parent,
            declaration,
            bound,
            sorted_bound,
        }
    }

    #[inline]
    fn contains_bound(&self, symbol: SymbolHandle) -> bool {
        if self.sorted_bound.is_empty() {
            self.bound.contains(&symbol)
        } else {
            self.sorted_bound
                .binary_search(&symbol_order_key(symbol))
                .is_ok()
        }
    }
}

impl<'program> ResolvedSignatureInputs<'program> {
    pub fn of(
        program: &'program crate::source_resolved::SymbolResolvedTrees,
        signature: &'program StateSignature,
    ) -> Self {
        let mut inputs = Self::default();
        inputs.signature(program, signature, None);
        inputs
    }

    pub fn of_expression(
        program: &'program crate::source_resolved::SymbolResolvedTrees,
        expression: crate::source_resolved::expression::ExpressionHandle,
    ) -> Self {
        let mut inputs = Self::default();
        inputs.scopes.push(SignatureInputScope::default());
        inputs.expression(program, expression, 0);
        inputs
    }

    pub fn is_bound(&self, mut scope: usize, symbol: SymbolHandle) -> bool {
        if !symbol.is_valid() {
            return false;
        }
        loop {
            let current = &self.scopes[scope];
            if current.contains_bound(symbol) {
                return true;
            }
            let Some(parent) = current.parent else {
                return false;
            };
            scope = parent;
        }
    }

    pub fn bound_symbols(&self, scope: usize) -> Vec<SymbolHandle> {
        let mut total = 0usize;
        let mut cursor = Some(scope);
        while let Some(index) = cursor {
            let current = &self.scopes[index];
            total += current.bound.len();
            cursor = current.parent;
        }
        let mut bound = Vec::with_capacity(total);
        let mut cursor = Some(scope);
        while let Some(index) = cursor {
            let current = &self.scopes[index];
            bound.extend_from_slice(&current.bound);
            cursor = current.parent;
        }
        bound
    }

    pub fn owns_result(&self, mut scope: usize, owner: SymbolHandle) -> bool {
        if !owner.is_valid() {
            return false;
        }
        loop {
            let current = &self.scopes[scope];
            if current.declaration == owner {
                return true;
            }
            let Some(parent) = current.parent else {
                return false;
            };
            scope = parent;
        }
    }

    pub fn has_unresolved_inputs(&self) -> bool {
        self.unresolved
    }

    fn symbol(&mut self, scope: usize, symbol: SymbolHandle) {
        if symbol.is_valid() {
            self.symbols.push((scope, symbol));
        } else {
            self.unresolved = true;
        }
    }

    fn signature(
        &mut self,
        program: &'program crate::source_resolved::SymbolResolvedTrees,
        signature: &'program StateSignature,
        parent: Option<usize>,
    ) {
        use crate::source_resolved::data::{MachineParameterContract, TypeParameterKind};
        let parameters = program.data_type_parameters(signature.type_parameters);
        let arguments = program.state_parameters(signature.parameters);
        let scope = self.scopes.len();
        let mut bound = Vec::with_capacity(
            parameters.len() + arguments.len() + signature.conformance_bounds.len(),
        );
        let mut has_invalid_bound = !signature.symbol.is_valid();
        for parameter in parameters {
            has_invalid_bound |= !parameter.symbol.is_valid();
            bound.push(parameter.symbol);
        }
        for argument in arguments {
            has_invalid_bound |= !argument.symbol.is_valid();
            bound.push(argument.symbol);
        }
        for conformance in &signature.conformance_bounds {
            has_invalid_bound |= !conformance.binder.is_valid();
            bound.push(conformance.binder);
        }
        self.scopes.push(SignatureInputScope::from_bound(
            parent,
            signature.symbol,
            bound,
        ));
        if has_invalid_bound {
            self.unresolved = true;
        }
        // A bound service contributes its declaration and actual arguments.
        // Unselected callback names retain their lexical input for later typing.
        for invocation in program.signature_invokes(signature.invokes) {
            match invocation {
                crate::source_resolved::signature::InvocationReference::Service {
                    service, ..
                } => {
                    self.service(program, scope, *service);
                }
                crate::source_resolved::signature::InvocationReference::Name(reference) => {
                    self.invocations.push((scope, &reference.name));
                    self.unresolved = true;
                }
            }
        }
        self.types.extend(
            arguments
                .iter()
                .map(|argument| (scope, &argument.type_reference)),
        );
        self.types
            .extend(signature.return_type.iter().map(|result| (scope, result)));
        for bound in &signature.conformance_bounds {
            self.symbol(scope, bound.trait_symbol);
            self.types.extend(
                program
                    .child_type_references(bound.arguments)
                    .iter()
                    .map(|reference| (scope, reference)),
            );
        }
        for parameter in parameters {
            match &parameter.kind {
                TypeParameterKind::Const { type_reference }
                | TypeParameterKind::Value { type_reference } => {
                    self.types.push((scope, type_reference))
                }
                TypeParameterKind::Proof { contract } => {
                    self.signature(program, contract, Some(scope))
                }
                TypeParameterKind::Machine { contract } => match contract {
                    MachineParameterContract::Structural(required) => {
                        self.signature(program, required, Some(scope))
                    }
                    MachineParameterContract::Nominal {
                        trait_definition,
                        requirement,
                        trait_arguments,
                        ..
                    } => {
                        self.symbol(scope, *trait_definition);
                        self.symbol(scope, *requirement);
                        self.types.extend(
                            program
                                .child_type_references(*trait_arguments)
                                .iter()
                                .map(|reference| (scope, reference)),
                        );
                    }
                    MachineParameterContract::AuthoredNominal {
                        trait_arguments, ..
                    } => {
                        self.unresolved = true;
                        self.types.extend(
                            program
                                .child_type_references(*trait_arguments)
                                .iter()
                                .map(|reference| (scope, reference)),
                        );
                    }
                    MachineParameterContract::Inferred => self.unresolved = true,
                    MachineParameterContract::RequirementIdentity => {}
                },
                TypeParameterKind::Proposition { contract } => {
                    let arguments = program.state_parameters(contract.parameters);
                    let nested = self.scopes.len();
                    let bound = arguments.iter().map(|argument| argument.symbol).collect();
                    self.scopes.push(SignatureInputScope::from_bound(
                        Some(scope),
                        SymbolHandle::default(),
                        bound,
                    ));
                    self.types.extend(
                        arguments
                            .iter()
                            .map(|argument| (nested, &argument.type_reference)),
                    );
                }
                TypeParameterKind::Type
                | TypeParameterKind::SomeType
                | TypeParameterKind::Implementation => {}
            }
        }
        for contract in program.signature_contracts(signature.contracts) {
            if let crate::source_resolved::signature::SignatureContractKind::EnsuresForResultCase {
                result_data,
                result_case,
            } = contract.kind
            {
                self.symbol(scope, result_data);
                self.symbol(scope, result_case);
            }
            for fact in program.proof_facts(contract.facts) {
                match fact {
                    crate::source_resolved::domain::ProofFact::Expression(expression) => {
                        self.expression(program, *expression, scope)
                    }
                    crate::source_resolved::domain::ProofFact::Membership(membership) => {
                        self.expression(program, membership.value, scope);
                        self.symbol(scope, membership.domain_symbol);
                        self.types.extend(
                            program
                                .child_type_references(membership.domain_arguments)
                                .iter()
                                .map(|reference| (scope, reference)),
                        );
                    }
                }
            }
        }
        for service in program
            .service_reach_rows
            .services(signature.service_reach_row)
        {
            self.service(program, scope, *service);
        }
    }

    fn service(
        &mut self,
        program: &'program crate::source_resolved::SymbolResolvedTrees,
        scope: usize,
        id: semantic_vocabulary::ServiceReachId,
    ) {
        let Some(row) = program.service_reaches.definition(id) else {
            self.unresolved = true;
            return;
        };
        self.symbol(scope, row.symbol);
        if let Some(application) = &row.application {
            self.types.extend(
                program
                    .child_type_references(application.arguments.arguments)
                    .iter()
                    .map(|argument| (scope, argument)),
            );
        }
    }

    fn static_argument(
        &mut self,
        program: &'program crate::source_resolved::SymbolResolvedTrees,
        argument: &'program crate::source_resolved::expression::StaticMachineArgument,
        scope: usize,
    ) {
        self.static_arguments.push((scope, argument));
        if argument.type_reference.is_valid() {
            self.types
                .push((scope, program.child_type_reference(argument.type_reference)));
        }
        if argument.symbol.is_valid() {
            self.symbol(scope, argument.symbol);
        } else if !argument.type_reference.is_valid() && argument.const_literal.is_none() {
            self.unresolved = true;
        }
        if let Some(application) = &argument.application {
            for argument in &application.arguments {
                self.static_argument(program, argument, scope);
            }
            if application.member.is_valid() {
                match program
                    .tables
                    .bodies
                    .expressions
                    .static_member(application.member)
                {
                    Some(member) => self.static_argument(program, member, scope),
                    None => self.unresolved = true,
                }
            }
        }
    }

    fn expression(
        &mut self,
        program: &'program crate::source_resolved::SymbolResolvedTrees,
        expression: crate::source_resolved::expression::ExpressionHandle,
        scope: usize,
    ) {
        use crate::source_resolved::expression::{ExpressionNode, MatchFieldAction, MatchPattern};
        if !expression.is_valid() {
            return;
        }
        let visit_key = (scope, expression.arena_index(), expression.generation());
        if !self.visited_expressions.insert(visit_key) {
            return;
        }
        self.expressions.push((scope, expression));
        let table = &program.tables.bodies.expressions;
        match table.expression(expression) {
            ExpressionNode::Name(path) => {
                if path.reserved_result_of.is_valid() {
                    if !self.owns_result(scope, path.reserved_result_of) {
                        self.symbol(scope, path.reserved_result_of);
                    }
                } else {
                    self.symbol(scope, path.symbol);
                }
                if path.head_symbol.is_valid() {
                    self.symbol(scope, path.head_symbol);
                }
                if !path.member_symbols.is_empty() {
                    self.symbols.extend(
                        table
                            .name_path_member_symbols(path.member_symbols)
                            .iter()
                            .copied()
                            .filter(|symbol| symbol.is_valid())
                            .map(|symbol| (scope, symbol)),
                    );
                }
            }
            ExpressionNode::Call(call) => {
                // Erased evidence operands have not acquired exact selections in
                // resolved trees. Their spelling cannot prove a closed input set.
                self.unresolved |= !call.evidence_arguments.is_empty();
                self.expression(program, call.callee, scope);
                self.expression(program, call.receiver, scope);
                if call.target_symbol.is_valid() {
                    self.symbol(scope, call.target_symbol);
                } else if !call.callee.is_valid() {
                    self.unresolved = true;
                }
                if call.requirement_application.is_valid() {
                    self.types.push((
                        scope,
                        program.child_type_reference(call.requirement_application),
                    ));
                }
                for argument in &call.machine_arguments {
                    self.static_argument(program, argument, scope);
                }
                for argument in table.expression_handles(call.arguments) {
                    self.expression(program, *argument, scope);
                }
            }
            // A signature names no statements; a block cannot be read as a
            // closed input set.
            ExpressionNode::Block(_) => self.unresolved = true,
            ExpressionNode::Match(matched) => {
                for subject in table.match_subject_values(*matched) {
                    self.expression(program, subject, scope);
                }
                for arm in table.match_arms(matched.arms) {
                    for &component in table.match_patterns(arm.patterns) {
                        match component {
                            MatchPattern::Value(value) => self.expression(program, value, scope),
                            MatchPattern::Destructure(pattern) => {
                                self.expression(program, pattern.head, scope);
                                self.expression(program, pattern.guard, scope);
                                self.expression(program, pattern.condition, scope);
                                if pattern.application_type.is_valid() {
                                    self.types.push((
                                        scope,
                                        program.child_type_reference(pattern.application_type),
                                    ));
                                }
                                for field in table.match_fields(pattern.fields) {
                                    self.symbol(scope, field.field_symbol);
                                    match &field.action {
                                        MatchFieldAction::Equal(value) => {
                                            self.expression(program, *value, scope)
                                        }
                                        MatchFieldAction::Bind(_) | MatchFieldAction::Waive => {}
                                    }
                                }
                            }
                            MatchPattern::Wildcard => {}
                        }
                    }
                    self.expression(program, arm.guard, scope);
                    self.expression(program, arm.value, scope);
                }
            }
            ExpressionNode::SavedSubject(saved) => {
                self.expression(program, saved.pattern_head, scope);
                if saved.capture.is_valid() {
                    self.expression(program, table.match_subject(saved.capture).subject, scope);
                }
            }
            ExpressionNode::ArrayLiteral(values) => {
                for value in table.expression_handles(*values) {
                    self.expression(program, *value, scope);
                }
            }
            ExpressionNode::Atomic(atomic) => {
                self.expression(program, atomic.value, scope);
                self.expression(program, atomic.result, scope);
            }
            ExpressionNode::Binary(binary) => {
                self.expression(program, binary.left, scope);
                self.expression(program, binary.right, scope);
            }
            ExpressionNode::Unary(unary) => self.expression(program, unary.operand, scope),
            ExpressionNode::Borrow(borrow) => self.expression(program, borrow.target, scope),
            ExpressionNode::Cast(cast) => {
                self.expression(program, cast.value, scope);
                if cast.target_type.is_valid() {
                    self.types
                        .push((scope, program.child_type_reference(cast.target_type)));
                }
                if cast.semantic_domain_symbol.is_valid() {
                    self.symbol(scope, cast.semantic_domain_symbol);
                }
                self.types.extend(
                    program
                        .child_type_references(cast.semantic_domain_arguments)
                        .iter()
                        .map(|reference| (scope, reference)),
                );
            }
            ExpressionNode::Indexed(indexed) => {
                self.expression(program, indexed.collection, scope);
                self.expression(program, indexed.index, scope);
            }
            ExpressionNode::Membership(membership) => {
                self.expression(program, membership.value, scope);
                for symbol in [
                    membership.domain_symbol,
                    membership.case_type_symbol,
                    membership.case_symbol,
                ] {
                    if symbol.is_valid() {
                        self.symbol(scope, symbol);
                    }
                }
                if !membership.domain_symbol.is_valid() && !membership.case_type_symbol.is_valid() {
                    self.unresolved = true;
                }
            }
            ExpressionNode::Member(member) => {
                self.expression(program, member.receiver, scope);
                self.symbol(scope, member.member_symbol);
            }
            ExpressionNode::RequirementBinding(binding) => {
                self.expression(program, binding.machine, scope);
                for symbol in [
                    binding.trait_symbol,
                    binding.declaring_trait_symbol,
                    binding.requirement_symbol,
                ] {
                    if symbol.is_valid() {
                        self.symbol(scope, symbol);
                    }
                }
                self.types.extend(
                    program
                        .child_type_references(binding.trait_arguments)
                        .iter()
                        .map(|reference| (scope, reference)),
                );
                if !binding.requirement_symbol.is_valid() {
                    self.unresolved = true;
                }
            }
            ExpressionNode::Range(range) => {
                self.expression(program, range.start, scope);
                self.expression(program, range.end, scope);
            }
            ExpressionNode::StructLiteral(literal) => {
                self.symbol(scope, literal.type_symbol);
                if let Some(case) = literal.case_symbol {
                    self.symbol(scope, case);
                }
                if literal.application_type.is_valid() {
                    self.types.push((
                        scope,
                        program.child_type_reference(literal.application_type),
                    ));
                }
                for field in table.struct_fields(literal.fields) {
                    self.symbol(scope, field.field_symbol);
                    self.expression(program, field.value, scope);
                }
            }
            ExpressionNode::TypeExpression(reference) | ExpressionNode::ZeroValue(reference) => {
                self.types
                    .push((scope, program.child_type_reference(*reference)));
            }
            ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::String(_) => {}
        }
    }
}

/// Value binding takes priority over declaration and builtin call shortcuts.
pub fn callee_uses_value_binding(
    symbols: &crate::source_symbols::SymbolTable,
    expressions: &crate::source_resolved::expression::ExpressionTable,
    callee: crate::source_resolved::expression::ExpressionHandle,
) -> bool {
    if !callee.is_valid() {
        return false;
    }
    let is_value_kind = |kind: symbols::SymbolKind| {
        matches!(
            kind,
            symbols::SymbolKind::Local
                | symbols::SymbolKind::Parameter
                | symbols::SymbolKind::Field
                | symbols::SymbolKind::Const,
        )
    };
    let value_symbol =
        |symbol: SymbolHandle| symbol.is_valid() && is_value_kind(symbols.get(symbol).kind);
    match expressions.expression(callee) {
        crate::source_resolved::expression::ExpressionNode::Name(path) => {
            // A qualified call names its final declaration. A local that
            // shadows a namespace cannot make its missing member callable, and
            // a `::`-qualified `Type::name` path cannot read a struct field as
            // a runtime callable value when a data type has both a field and an
            // attached machine with the same name.
            let symbol_kind = path
                .symbol
                .is_valid()
                .then(|| symbols.get(path.symbol).kind);
            let is_qualified_field =
                path.members.count() > 1 && symbol_kind == Some(symbols::SymbolKind::Field);
            (!is_qualified_field && symbol_kind.is_some_and(is_value_kind))
                || (path.members.count() == 1 && value_symbol(path.head_symbol))
        }
        crate::source_resolved::expression::ExpressionNode::Member(member) => {
            value_symbol(member.member_symbol)
        }
        crate::source_resolved::expression::ExpressionNode::TypeExpression(_) => false,
        _ => true,
    }
}

#[cfg(test)]
mod visited_expression_set_tests {
    use super::VisitedExpressionSet;

    #[test]
    fn open_addressed_set_deduplicates_and_rehashes_cleanly() {
        let mut visited = VisitedExpressionSet::default();
        assert!(visited.slots.is_empty());
        assert!(visited.insert((1, 5, 1)));
        assert!(visited.insert((0, 9, 1)));
        assert!(!visited.insert((1, 5, 1)));
        assert!(visited.insert((1, 5, 2)));
        // Force multiple rehashes across scopes, indices, and generations.
        for scope in 0..4usize {
            for arena_index in 0..16u32 {
                let inserted = visited.insert((scope, arena_index, 3));
                assert!(inserted);
                assert!(!visited.insert((scope, arena_index, 3)));
            }
        }
        assert_eq!(visited.count, 3 + 64);
        assert!(visited.slots.len() >= 128);
        assert!(!visited.insert((0, 9, 1)));
        assert!(!visited.insert((1, 5, 2)));
    }
}
