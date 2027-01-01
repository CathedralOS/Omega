// Stage 03 cyclic contract rejection (`wiki/spec/language/state_contracts.md#explicit-call-contracts`).
//
// Builds the directed machine call graph over contract clauses (`requires` / `ensures`) and
// machine bodies, computes strongly connected components via Tarjan's algorithm, and rejects
// any contract edge `(owner, callee)` whose endpoints lie in the same SCC. That catches
// direct self-calls, mutual contract cycles, and cycles routed through non-recursive helper
// bodies while permitting valid recursive predicates called from an acyclic contract.

use super::*;
use syntax_trees::expression::{MatchFieldAction, MatchPattern};
use syntax_trees::item::{ConformanceMember, ProofFact};
use syntax_trees::statement::{StatementHandle, StatementNode, TransitionGuardNode};

struct MachineContractNode<'input> {
    symbol: u32,
    machine: &'input Machine,
}

impl<'input> SideTableTyper<'input> {
    pub(super) fn check_cyclic_contracts(&mut self) {
        let mut machines: Vec<MachineContractNode<'input>> = Vec::new();
        for &item_handle in &self.ast.roots.items {
            self.collect_contract_cycle_machines(item_handle, &mut machines);
        }
        if machines.is_empty() {
            return;
        }

        let mut symbol_to_index: Vec<(u32, usize)> = machines
            .iter()
            .enumerate()
            .map(|(index, entry)| (entry.symbol, index))
            .collect();
        symbol_to_index.sort_unstable_by_key(|&(symbol, _)| symbol);

        let machine_count = machines.len();
        let mut contract_edges: Vec<Vec<(usize, SourceSpan)>> = vec![Vec::new(); machine_count];
        let mut has_contract_edge = false;

        for (owner_index, entry) in machines.iter().enumerate() {
            self.collect_machine_contract_edges(
                entry.machine,
                &symbol_to_index,
                &mut contract_edges[owner_index],
            );
            if !contract_edges[owner_index].is_empty() {
                has_contract_edge = true;
            }
        }
        if !has_contract_edge {
            return;
        }

        let mut body_edges: Vec<Vec<usize>> = vec![Vec::new(); machine_count];
        for (owner_index, entry) in machines.iter().enumerate() {
            self.collect_machine_body_edges(
                entry.machine,
                &symbol_to_index,
                &mut body_edges[owner_index],
            );
        }

        let component_of = compute_strongly_connected_components(&contract_edges, &body_edges);
        for (owner_index, edges) in contract_edges.iter().enumerate() {
            let mut reported_callees: Vec<usize> = Vec::new();
            for &(callee_index, call_span) in edges {
                if component_of[owner_index] != component_of[callee_index] {
                    continue;
                }
                if reported_callees.contains(&callee_index) {
                    continue;
                }
                reported_callees.push(callee_index);
                let owner_name = machines[owner_index].machine.name.as_str(self.ast);
                let callee_name = machines[callee_index].machine.name.as_str(self.ast);
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    call_span,
                    None,
                    None,
                    format!(
                        "cyclic contract: machine `{owner_name}` calls `{callee_name}` in a contract cycle"
                    ),
                );
            }
        }
    }

    fn collect_contract_cycle_machines(
        &self,
        item_handle: ItemHandle,
        machines: &mut Vec<MachineContractNode<'input>>,
    ) {
        let item_symbol = self.resolved.item_symbol(self.dense_index, item_handle);
        match self.ast.items.item(item_handle) {
            Item::Machine(machine) => {
                if let Some(symbol) = item_symbol {
                    machines.push(MachineContractNode {
                        symbol: symbol.raw(),
                        machine,
                    });
                }
                for nested_handle in machine.nested_machines.handles() {
                    self.collect_contract_cycle_machines(nested_handle, machines);
                }
            }
            Item::Conformance(conformance) => {
                let conformance_symbol = item_symbol.map_or(0, SymbolId::raw);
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
                            if let Some(member_symbol) = self
                                .resolved
                                .conformance_member_symbol(conformance_symbol, ordinal)
                            {
                                machines.push(MachineContractNode {
                                    symbol: member_symbol.raw(),
                                    machine,
                                });
                            }
                            for nested_handle in machine.nested_machines.handles() {
                                self.collect_contract_cycle_machines(nested_handle, machines);
                            }
                        }
                        ConformanceMember::Selection { .. } => {}
                    }
                }
            }
            Item::Trait(trait_def) => {
                for &signature_handle in self.ast.items.state_signatures(trait_def.machines) {
                    let signature = self.ast.items.state_signature(signature_handle);
                    if let Some(default_body) = signature.default_body {
                        for nested_handle in default_body.nested_machines.handles() {
                            self.collect_contract_cycle_machines(nested_handle, machines);
                        }
                    }
                }
            }
            Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::TypeAlias(_)
            | Item::Use(_) => {}
        }
    }

    fn collect_machine_contract_edges(
        &self,
        machine: &Machine,
        symbol_to_index: &[(u32, usize)],
        edges: &mut Vec<(usize, SourceSpan)>,
    ) {
        self.collect_clause_list_edges(machine.contracts, symbol_to_index, edges);
        for &state_handle in self.ast.items.state_handles(machine.states) {
            let state = self.ast.items.state(state_handle);
            self.collect_clause_list_edges(state.contracts, symbol_to_index, edges);
        }
    }

    fn collect_clause_list_edges(
        &self,
        contracts: arena::HandleSpan<CapabilityContract>,
        symbol_to_index: &[(u32, usize)],
        edges: &mut Vec<(usize, SourceSpan)>,
    ) {
        for contract in self.ast.items.capability_contracts(contracts) {
            match contract.kind {
                CapabilityContractKind::Requires
                | CapabilityContractKind::Ensures
                | CapabilityContractKind::EnsuresForResultCase { .. } => {
                    for fact in self.ast.items.proof_facts(contract.facts) {
                        match fact {
                            ProofFact::Expression(expression) => {
                                self.collect_expression_call_edges(
                                    *expression,
                                    symbol_to_index,
                                    edges,
                                );
                            }
                            ProofFact::Membership(membership) => {
                                self.collect_expression_call_edges(
                                    membership.value,
                                    symbol_to_index,
                                    edges,
                                );
                            }
                        }
                    }
                }
                CapabilityContractKind::Crashes { .. }
                | CapabilityContractKind::CallbackDelegation { .. } => {}
            }
        }
    }

    fn collect_machine_body_edges(
        &self,
        machine: &Machine,
        symbol_to_index: &[(u32, usize)],
        edges: &mut Vec<usize>,
    ) {
        let mut call_edges: Vec<(usize, SourceSpan)> = Vec::new();
        for &state_handle in self.ast.items.state_handles(machine.states) {
            let state = self.ast.items.state(state_handle);
            for &statement in self.ast.items.statements(state.statements) {
                self.collect_statement_call_edges(statement, symbol_to_index, &mut call_edges);
            }
        }
        edges.reserve(call_edges.len());
        for (callee_index, _) in call_edges {
            if !edges.contains(&callee_index) {
                edges.push(callee_index);
            }
        }
    }

    fn collect_statement_call_edges(
        &self,
        statement_handle: StatementHandle,
        symbol_to_index: &[(u32, usize)],
        edges: &mut Vec<(usize, SourceSpan)>,
    ) {
        if !statement_handle.is_valid() {
            return;
        }
        match self.ast.statements.statement(statement_handle) {
            StatementNode::Assignment(assignment) => {
                self.collect_expression_call_edges(assignment.target, symbol_to_index, edges);
                self.collect_expression_call_edges(assignment.value, symbol_to_index, edges);
            }
            StatementNode::Call(call) => {
                self.collect_expression_call_edges(call.expression, symbol_to_index, edges);
            }
            StatementNode::ProofOutputBindingStatement(binding) => {
                self.collect_expression_call_edges(binding.call, symbol_to_index, edges);
            }
            StatementNode::Expression(expression) => {
                self.collect_expression_call_edges(*expression, symbol_to_index, edges);
            }
            StatementNode::LocalData(local_handle) => {
                let local = self.ast.statements.local_data(*local_handle);
                self.collect_expression_call_edges(local.initial_value, symbol_to_index, edges);
            }
            StatementNode::Transition(transition_handle) => {
                let transition = self.ast.statements.transition(*transition_handle);
                for pattern in self.ast.statements.transition_patterns(transition.patterns) {
                    self.collect_expression_call_edges(pattern.subject, symbol_to_index, edges);
                    self.collect_expression_call_edges(
                        pattern.pattern.head,
                        symbol_to_index,
                        edges,
                    );
                    for field in self.ast.expressions.match_fields(pattern.pattern.fields) {
                        if let MatchFieldAction::Equal(value) = field.action {
                            self.collect_expression_call_edges(value, symbol_to_index, edges);
                        }
                    }
                    self.collect_expression_call_edges(
                        pattern.pattern.guard,
                        symbol_to_index,
                        edges,
                    );
                }
                if let TransitionGuardNode::When(guard) = transition.guard {
                    self.collect_expression_call_edges(guard, symbol_to_index, edges);
                }
                for target_handle in transition.targets() {
                    if let Some(target_expression) = self
                        .ast
                        .statements
                        .transition_target(target_handle)
                        .expression()
                    {
                        self.collect_expression_call_edges(
                            target_expression,
                            symbol_to_index,
                            edges,
                        );
                    }
                }
            }
            StatementNode::Dispatch(dispatch_handle) => {
                let dispatch = self.ast.statements.dispatch(*dispatch_handle);
                dispatch.visit_operands(self.ast, |operand| {
                    self.collect_expression_call_edges(operand, symbol_to_index, edges);
                });
            }
            StatementNode::AssemblyFact(fact) => {
                self.collect_expression_call_edges(fact.expression, symbol_to_index, edges);
            }
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AuthoredAssembly(_) => {}
        }
    }

    fn collect_expression_call_edges(
        &self,
        expression_handle: ExpressionHandle,
        symbol_to_index: &[(u32, usize)],
        edges: &mut Vec<(usize, SourceSpan)>,
    ) {
        if !expression_handle.is_valid() {
            return;
        }
        match self.ast.expressions.expression(expression_handle) {
            ExpressionNode::Call(_) => {
                let call = self.ast.expressions.call(expression_handle);
                if let Some(target_symbol) = self
                    .dense_index
                    .expression_slot(expression_handle)
                    .and_then(|slot| self.typed.call_target_for_expression(slot))
                    .or_else(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, expression_handle)
                            .map(SymbolId::raw)
                    })
                    .or_else(|| {
                        call.callee.is_valid().then(|| {
                            self.resolved
                                .expression_symbol(self.dense_index, call.callee)
                                .map(SymbolId::raw)
                        })?
                    })
                    && let Ok(position) =
                        symbol_to_index.binary_search_by_key(&target_symbol, |&(sym, _)| sym)
                {
                    let callee_index = symbol_to_index[position].1;
                    edges.push((
                        callee_index,
                        self.ast.expressions.source_span(expression_handle),
                    ));
                }
                self.collect_expression_call_edges(call.receiver, symbol_to_index, edges);
                self.collect_expression_call_edges(call.callee, symbol_to_index, edges);
                for &argument in self.ast.expressions.expression_handles(call.arguments) {
                    self.collect_expression_call_edges(argument, symbol_to_index, edges);
                }
            }
            ExpressionNode::Binary(binary) => {
                self.collect_expression_call_edges(binary.left, symbol_to_index, edges);
                self.collect_expression_call_edges(binary.right, symbol_to_index, edges);
            }
            ExpressionNode::Unary(unary) => {
                self.collect_expression_call_edges(unary.operand, symbol_to_index, edges);
            }
            ExpressionNode::Cast(cast_handle) => {
                let cast = self.ast.expressions.cast(*cast_handle);
                self.collect_expression_call_edges(cast.value, symbol_to_index, edges);
            }
            ExpressionNode::Indexed(indexed) => {
                self.collect_expression_call_edges(indexed.collection, symbol_to_index, edges);
                self.collect_expression_call_edges(indexed.index, symbol_to_index, edges);
            }
            ExpressionNode::Member(member_handle) => {
                let member = self.ast.expressions.member(*member_handle);
                self.collect_expression_call_edges(member.receiver, symbol_to_index, edges);
            }
            ExpressionNode::Membership(membership_handle) => {
                let membership = self.ast.expressions.membership(*membership_handle);
                self.collect_expression_call_edges(membership.value, symbol_to_index, edges);
            }
            ExpressionNode::Borrow(borrow) => {
                self.collect_expression_call_edges(borrow.target, symbol_to_index, edges);
            }
            ExpressionNode::Range(range) => {
                self.collect_expression_call_edges(range.start, symbol_to_index, edges);
                self.collect_expression_call_edges(range.end, symbol_to_index, edges);
            }
            ExpressionNode::ArrayLiteral(elements) => {
                for &element in self.ast.expressions.expression_handles(*elements) {
                    self.collect_expression_call_edges(element, symbol_to_index, edges);
                }
            }
            ExpressionNode::StructLiteral(struct_handle) => {
                let literal = self.ast.expressions.struct_literal(*struct_handle);
                for field in self.ast.expressions.struct_fields(literal.fields) {
                    self.collect_expression_call_edges(field.value, symbol_to_index, edges);
                }
            }
            ExpressionNode::Atomic(atomic) => {
                self.collect_expression_call_edges(atomic.value, symbol_to_index, edges);
                self.collect_expression_call_edges(atomic.result, symbol_to_index, edges);
            }
            ExpressionNode::Match(match_expression) => {
                for &capture_handle in self.ast.expressions.match_captures(*match_expression) {
                    let subject = self.ast.expressions.match_subject(capture_handle).subject;
                    self.collect_expression_call_edges(subject, symbol_to_index, edges);
                }
                for arm in self.ast.expressions.match_arms(match_expression.arms) {
                    for &pattern in self.ast.expressions.match_patterns(arm.patterns) {
                        match pattern {
                            MatchPattern::Wildcard => {}
                            MatchPattern::Value(value) => {
                                self.collect_expression_call_edges(value, symbol_to_index, edges);
                            }
                            MatchPattern::Destructure(destructure) => {
                                self.collect_expression_call_edges(
                                    destructure.head,
                                    symbol_to_index,
                                    edges,
                                );
                                for field in self.ast.expressions.match_fields(destructure.fields) {
                                    if let MatchFieldAction::Equal(value) = field.action {
                                        self.collect_expression_call_edges(
                                            value,
                                            symbol_to_index,
                                            edges,
                                        );
                                    }
                                }
                                self.collect_expression_call_edges(
                                    destructure.guard,
                                    symbol_to_index,
                                    edges,
                                );
                            }
                        }
                    }
                    self.collect_expression_call_edges(arm.guard, symbol_to_index, edges);
                    self.collect_expression_call_edges(arm.value, symbol_to_index, edges);
                }
            }
            ExpressionNode::Block(block) => {
                for &statement in self.ast.statements.block_statements(block.statements) {
                    self.collect_statement_call_edges(statement, symbol_to_index, edges);
                }
                self.collect_expression_call_edges(block.tail, symbol_to_index, edges);
            }
            ExpressionNode::SavedSubject(saved) => {
                self.collect_expression_call_edges(saved.pattern_head, symbol_to_index, edges);
            }
            ExpressionNode::RequirementBinding(binding) => {
                self.collect_expression_call_edges(binding.machine, symbol_to_index, edges);
            }
            ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::String(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }
}

fn compute_strongly_connected_components(
    contract_edges: &[Vec<(usize, SourceSpan)>],
    body_edges: &[Vec<usize>],
) -> Vec<u32> {
    let node_count = contract_edges.len();
    let mut discovery_index = vec![0u32; node_count];
    let mut low_link = vec![0u32; node_count];
    let mut on_stack = vec![false; node_count];
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(node_count);
    let mut component_of = vec![0u32; node_count];
    let mut next_discovery = 1u32;
    let mut next_component = 1u32;

    // Iterative Tarjan DFS to avoid stack overflow on deep call graphs.
    struct Frame {
        node: usize,
        contract_cursor: usize,
        body_cursor: usize,
    }
    let mut dfs_stack: Vec<Frame> = Vec::new();

    for start_node in 0..node_count {
        if discovery_index[start_node] != 0 {
            continue;
        }
        discovery_index[start_node] = next_discovery;
        low_link[start_node] = next_discovery;
        next_discovery += 1;
        tarjan_stack.push(start_node);
        on_stack[start_node] = true;
        dfs_stack.push(Frame {
            node: start_node,
            contract_cursor: 0,
            body_cursor: 0,
        });

        while let Some(frame) = dfs_stack.last_mut() {
            let current = frame.node;
            let next_neighbor = if frame.contract_cursor < contract_edges[current].len() {
                let neighbor = contract_edges[current][frame.contract_cursor].0;
                frame.contract_cursor += 1;
                Some(neighbor)
            } else if frame.body_cursor < body_edges[current].len() {
                let neighbor = body_edges[current][frame.body_cursor];
                frame.body_cursor += 1;
                Some(neighbor)
            } else {
                None
            };

            if let Some(neighbor) = next_neighbor {
                if discovery_index[neighbor] == 0 {
                    discovery_index[neighbor] = next_discovery;
                    low_link[neighbor] = next_discovery;
                    next_discovery += 1;
                    tarjan_stack.push(neighbor);
                    on_stack[neighbor] = true;
                    dfs_stack.push(Frame {
                        node: neighbor,
                        contract_cursor: 0,
                        body_cursor: 0,
                    });
                } else if on_stack[neighbor] {
                    low_link[current] = low_link[current].min(discovery_index[neighbor]);
                }
            } else {
                if low_link[current] == discovery_index[current] {
                    let component_id = next_component;
                    next_component += 1;
                    while let Some(member) = tarjan_stack.pop() {
                        on_stack[member] = false;
                        component_of[member] = component_id;
                        if member == current {
                            break;
                        }
                    }
                }
                dfs_stack.pop();
                if let Some(parent) = dfs_stack.last() {
                    low_link[parent.node] = low_link[parent.node].min(low_link[current]);
                }
            }
        }
    }

    component_of
}
