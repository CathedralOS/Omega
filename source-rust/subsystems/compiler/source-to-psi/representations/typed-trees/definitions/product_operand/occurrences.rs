use crate::declaration_selection::ProductDeclarationRequest;
use crate::source_state::{
    TypedTrees,
    expression::{BuildSelectionRequest, ExpressionHandle},
    machine::Machine,
    references::{StaticArgumentCall, TypedReferences},
};
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Clone)]
pub struct ProductSelectionOccurrence {
    pub machine: SymbolHandle,
    pub state: SymbolHandle,
    pub expression: ExpressionHandle,
    pub request: Arc<ProductDeclarationRequest>,
}

pub fn collect_product_selection_occurrences(
    program: &TypedTrees,
) -> Vec<ProductSelectionOccurrence> {
    selections_in_machines(program, program.machines().iter())
}

pub fn selections_in_machines<'a>(
    program: &TypedTrees,
    machines: impl IntoIterator<Item = &'a Machine>,
) -> Vec<ProductSelectionOccurrence> {
    let mut occurrences = Vec::new();
    visit_build_selection_occurrences(program, machines, |machine, state, expression, request| {
        if let BuildSelectionRequest::Declaration(request) = request {
            occurrences.push(ProductSelectionOccurrence {
                machine,
                state,
                expression,
                request: Arc::clone(request),
            });
        }
    });
    occurrences
}

/// Visit the typed Build selections within the requested machines. Each call
/// carries its author and expression so admission can rejoin the executed selection.
pub fn visit_build_selection_occurrences<'a>(
    program: &TypedTrees,
    machines: impl IntoIterator<Item = &'a Machine>,
    visit: impl FnMut(SymbolHandle, SymbolHandle, ExpressionHandle, &BuildSelectionRequest),
) {
    if !program.expression_table.has_build_selection_requests() {
        return;
    }
    let mut census = Census {
        machine: SymbolHandle::invalid(),
        state: SymbolHandle::invalid(),
        heads: Vec::new(),
        visited: Vec::new(),
        visit,
    };
    for machine in machines {
        census.machine = machine.symbol;
        for state in program.machine_states(machine) {
            let statements = program.statement_table.statements(state.statement_nodes);
            if statements.is_empty() {
                continue;
            }
            if census.heads.is_empty() {
                census
                    .heads
                    .resize(program.expression_table.expression_count(), 0);
            }
            census.state = state.symbol;
            for (handle, _) in census.visited.drain(..) {
                census.heads[handle.arena_index() as usize] = 0;
            }
            for statement in statements {
                program.tables.visit_expression_roots(statement, |_, root| {
                    crate::source_state::references::visit_expression(program, &mut census, root);
                });
            }
        }
    }
}

struct Census<Visit> {
    machine: SymbolHandle,
    state: SymbolHandle,
    // Slots can occur on several expression pages. The chain keeps full handles.
    heads: Vec<usize>,
    visited: Vec<(ExpressionHandle, usize)>,
    visit: Visit,
}
impl<Visit> Extend<SymbolHandle> for Census<Visit> {
    fn extend<Symbols: IntoIterator<Item = SymbolHandle>>(&mut self, _: Symbols) {}
}
impl<Visit> TypedReferences for Census<Visit>
where
    Visit: FnMut(SymbolHandle, SymbolHandle, ExpressionHandle, &BuildSelectionRequest),
{
    fn collects_symbols(&self) -> bool {
        false
    }
    fn expression(&mut self, expression: ExpressionHandle) -> bool {
        let index = expression.arena_index() as usize;
        if self.heads.len() <= index {
            self.heads.resize(index + 1, 0);
        }
        let head = self.heads[index];
        let mut link = head;
        while link != 0 {
            let (seen, previous) = self.visited[link - 1];
            if seen == expression {
                return false;
            }
            link = previous;
        }
        self.visited.push((expression, head));
        self.heads[index] = self.visited.len();
        true
    }
    fn call_arguments(&mut self, program: &TypedTrees, call: StaticArgumentCall<'_>) -> bool {
        if let StaticArgumentCall::Expression(expression, call) = call
            && let Some(request) = program
                .expression_table
                .build_selection_request(call.build_selection)
        {
            (self.visit)(self.machine, self.state, expression, request);
        }
        true
    }
}
